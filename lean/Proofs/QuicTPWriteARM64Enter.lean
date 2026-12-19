import Proofs.QuicTPWriteARM64Resume

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

def enterLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 0),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 8),4,[(.read,field p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 16),4,[(.read,field p b 32,8)]⟩]

def emitLog (p : Profile) (b : Buffers) (k : Fin 6) (off n : Nat) :=
  enterLog p b k ++ copyLog b (integerIndex k) (field p b 40) off n

theorem enter (e : Loaded l a) (h : Reload os.profile a.b (bytes s.mem) key v off)
    (position : At a s (resumeOffset k + 0)) (sp : s.sp = a.b.fp os.profile)
    (zero : reg s 0 = 0) (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t, Runs a (emitLog os.profile a.b k off (TPInt.encode key v).length) s t ∧
      Copied a (integerIndex k) (field os.profile a.b 40) (TPInt.encode key v) off s t := by
  have g := e.geometry
  have p32 := position
  have work : a.b.work os.profile = s.sp := by
    rw [sp];cases os <;> simp [Buffers.work,Quic.HeapAlloc.ARM64.OS.profile]
  have cursor : field os.profile a.b 24 = s.sp + 24 := by
    rw [field,work];rfl
  have out : field os.profile a.b 32 = s.sp + 32 := by
    rw [field,work];rfl
  have wire : field os.profile a.b 40 = s.sp + 40 := by
    rw [field,work];rfl
  have aligned : s.spAligned = true := Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [sp]; exact g.fp_aligned)
  let u40 := opb4000040 s
  have r32 := resumeAt0 e p32

  have taken : u40 = {s with pc := s.pc + 8} := by
    have zero : reg s 0#5 = 0#64 := zero
    simp [u40,opb4000040,zero]
  have p40 : At a u40 (resumeOffset k + 8) := by
    rw [taken]
    refine ⟨?_,p32.live,p32.frame⟩
    change s.pc + BitVec.ofNat 64 8 = _
    rw [p32.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have sp40 : u40.sp = s.sp := by rw [taken]
  have mem40 : u40.mem = s.mem := by rw [taken]
  have regs40 : u40.regs = s.regs := by rw [taken]
  have vec40 : u40.vregs = s.vregs := by rw [taken]
  let u44 := opf9400fe0 u40
  have r40 := resumeAt8 e p40 (by rw [show u40.spAligned = s.spAligned by rw [taken];rfl];exact aligned)
    (by change u40.mem.canRead (u40.sp+24) 8 = true; rw [sp40,mem40]; exact Framed.read e position.frame _ _ (by rw [← cursor];exact h.cursor.scope))
  have p44 : At a u44 (resumeOffset k + 12) := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.pc + BitVec.ofNat 64 4 = _
    rw [p40.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u48 := op9100a3e1 u44
  have r44 := resumeAt12 e p44
  have p48 : At a u48 (resumeOffset k + 16) := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.pc + BitVec.ofNat 64 4 = _
    rw [p44.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u52 := opf94013e2 u48
  have r48 := resumeAt16 e p48 (by change u40.spAligned = true; rw [taken];exact aligned)
    (by change u40.mem.canRead (u40.sp+32) 8 = true; rw [sp40,mem40]; exact Framed.read e position.frame _ _ (by rw [← out];exact h.count.scope))
  have p52 : At a u52 (resumeOffset k + 20) := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + BitVec.ofNat 64 4 = _
    rw [p48.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r32.append (r40.append (r44.append r48))
  have dst : u40.mem.read64 (u40.sp+24) = dest a.b off := by
    rw [mem40,sp40,← cursor,read_word _ _ h.cursor.fit,h.cursor.value]
  have count : u40.mem.read64 (u40.sp+32) = BitVec.ofNat 64 (TPInt.encode key v).length := by
    rw [mem40,sp40,← out,read_word _ _ h.count.fit,h.count.value]

  rw [resumeCopy] at p52
  have mem : bytes u52.mem = bytes s.mem := congrArg bytes mem40
  have wireData := h.wire
  rw [← mem] at wireData
  have src : reg u52 1 = field os.profile a.b 40 := by
    change u40.sp + 40 = _
    rw [sp40,wire]
  obtain ⟨u,run2,c⟩ := copyBytes e wireData fit p52 dst src count (sp40.trans sp)
  have path : Runs a (enterLog os.profile a.b k) s u52 := by
    have ea : u48.sp = s.sp := sp40
    simp only [observe,ea,sp40,← cursor,← out] at run
    exact run
  have data := c.data
  rw [mem] at data
  refine ⟨u,path.append run2,c.pc,data,c.dst,c.sp,c.vector.trans vec40,?_⟩
  intro j hj lt
  refine (c.kept j hj lt).trans ?_
  change (((u40.regs.write 0 _).write 1 _).write 2 _).read j = _
  simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
    if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 0 by bv_omega),regs40]

end Quic.TPWrite.ARM64
