import Proofs.QuicAckFrameARM64Loop

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {off : Nat}

def enterLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 32),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 40),4,[(.read,b.cursor p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 44),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 48),4,[(.read,b.out p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 52),4,[]⟩]

theorem enter (e : Loaded l a) {base : State} (h : Encoded a k v (dest a.b off) base s)
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (enterLog os.profile a.b k) s t ∧ Moving a k v off s t 0 := by
  have g := e.geometry
  have p32 := h.position
  have work : a.b.work os.profile = s.sp := by
    rw [h.sp];cases os <;> simp [Buffers.work,Quic.HeapAlloc.ARM64.OS.profile]
  have cursor : a.b.cursor os.profile = s.sp + 32 := by
    rw [Buffers.cursor,work]
  have out : a.b.out os.profile = s.sp + 16 := by
    rw [Buffers.out,work]
  have wire : a.b.wire os.profile = s.sp + 24 := by
    rw [Buffers.wire,work]
  have aligned : s.spAligned = true := aligned_sp e (by rw [h.sp,frame_eq _ os])
  let u40 := opb4000040 s
  have r32 := putAt32 e p32

  have taken : u40 = {s with pc := s.pc + 8} := by
    have zero : reg s 0#5 = 0#64 := h.zero
    simp [u40,opb4000040,zero]
  have p40 : At a u40 (putBegin k + 40) := by
    rw [taken]
    refine ⟨?_,p32.live,p32.frame⟩
    change s.pc + BitVec.ofNat 64 8 = _
    rw [p32.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have sp40 : u40.sp = s.sp := by rw [taken]
  have mem40 : u40.mem = s.mem := by rw [taken]
  have regs40 : u40.regs = s.regs := by rw [taken]
  have vec40 : u40.vregs = s.vregs := by rw [taken]
  let u44 := opf94013e0 u40
  have r40 := putAt40 e p40 (by rw [show u40.spAligned = s.spAligned by rw [taken];rfl];exact aligned)
    (by change u40.mem.canRead (u40.sp+32) 8 = true; rw [sp40,mem40]; exact Framed.read e h.position.frame _ _ (.inr (.inr (.inr (by rw [← cursor];exact g.cursorCell.read)))))
  have p44 : At a u44 (putBegin k + 44) := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.pc + BitVec.ofNat 64 4 = _
    rw [p40.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u48 := op910063e1 u44
  have r44 := putAt44 e p44
  have p48 : At a u48 (putBegin k + 48) := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.pc + BitVec.ofNat 64 4 = _
    rw [p44.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u52 := opf9400be2 u48
  have r48 := putAt48 e p48 (by change u40.spAligned = true; rw [taken];exact aligned)
    (by change u40.mem.canRead (u40.sp+16) 8 = true; rw [sp40,mem40]; exact Framed.read e h.position.frame _ _ (.inr (.inr (.inr (by rw [← out];exact g.outCell.read)))))
  have p52 : At a u52 (putBegin k + 52) := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + BitVec.ofNat 64 4 = _
    rw [p48.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u56 := op8b020003 u52
  have r52 := putAt52 e p52
  have p56 : At a u56 (putBegin k + 56) := by
    refine ⟨?_,p52.live,p52.frame⟩
    change u52.pc + BitVec.ofNat 64 4 = _
    rw [p52.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r32.append (r40.append (r44.append (r48.append (r52))))
  have dst : u40.mem.read64 (u40.sp+32) = dest a.b off := by
    rw [mem40,sp40,← cursor,read_word _ _ g.cursorCell.fit,h.cursor]
  have count : u40.mem.read64 (u40.sp+16) = BitVec.ofNat 64 (Varint.encodeList v).length := by
    rw [mem40,sp40,← out,read_word _ _ g.outCell.fit,h.size]

  refine ⟨u56,?_,?_,?_,dst,?_,?_,sp40.trans h.sp,vec40,?_⟩
  · have ea : u48.sp = s.sp := sp40
    simp only [observe,ea,sp40,← cursor,← out] at run
    exact run
  · rw [if_neg (Nat.ne_of_lt (widthPos v))]
    exact p56
  · change Copying _ _ _ (bytes u40.mem) _ _ _
    rw [mem40]
    exact Copying.start h.wire fit
  · change u40.sp + 24 = a.b.wire os.profile + 0
    rw [sp40,wire];exact (BitVec.add_zero _).symm
  · change u40.mem.read64 (u40.sp+32) + u40.mem.read64 (u40.sp+16) = _
    rw [dst,count,dest_add]
  · intro j hj lt
    change ((((u40.regs.write 0 _).write 1 _).write 2 _).write 3 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 3 by bv_omega),
      if_neg (show j ≠ 2 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 0 by bv_omega),regs40]

end Quic.AckFrame.ARM64
