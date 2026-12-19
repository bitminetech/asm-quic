import Proofs.QuicTPWriteX86Resume

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

theorem canonicalAt (e : Loaded l a) {i : Nat} (hi : i < 620) :
    canonical (a.b.entry + BitVec.ofNat 64 i) = true :=
  (e.executable _ (e.geometry.site (d := i) (by rw [size]; exact hi))).2

theorem testZero (s : Cpu) (h : s.regs.rax = 0) : Cc.e.eval (op85c0 s).flags = true := by
  change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = true
  rw [h]
  rfl

def enterLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 0),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 2),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 6),5,[(.read,field p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 11),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 16),5,[(.read,field p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (resumeOffset k + 21),3,[]⟩]

def emitLog (p : Profile) (b : Buffers) (k : Fin 6) (off n : Nat) :=
  enterLog p b k ++ copyLog b (integerIndex k) (field p b 40) off n

theorem enter (e : Loaded l a) (h : Reload os.profile a.b (bytes s.mem) key v off)
    (position : At a s (resumeOffset k + 0)) (sp : s.regs.rsp = a.b.fp os.profile)
    (zero : s.regs.rax = 0) (df : s.flags.df = false) (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t, Runs a (emitLog os.profile a.b k off (TPInt.encode key v).length) s t ∧
      Copied a (integerIndex k) (field os.profile a.b 40) (TPInt.encode key v) off s t := by
  have g := e.geometry
  have p39 := position
  have work : a.b.work os.profile = s.regs.rsp + 32 := by
    rw [sp];cases os <;> rfl
  have cursor : field os.profile a.b 24 = s.regs.rsp + 56 := by
    rw [field,work,BitVec.add_assoc];rfl
  have out : field os.profile a.b 32 = s.regs.rsp + 64 := by
    rw [field,work,BitVec.add_assoc];rfl
  have wire : field os.profile a.b 40 = s.regs.rsp + 72 := by
    rw [field,work,BitVec.add_assoc];rfl
  let u41 := op85c0 s
  have r39 := resumeAt0 e p39
  have p41 : At a u41 (resumeOffset k + 2) := by
    refine ⟨?_,p39.live,p39.frame⟩
    change s.rip + BitVec.ofNat 64 2 = _
    rw [p39.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u45 := op7402 u41
  have r41 := resumeAt2 e p41

  have jump : u41.rip + 2 + 2 = a.b.entry + BitVec.ofNat 64 (resumeOffset k + 6) := by
    change u41.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = _
    rw [p41.pc,BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
  have canon : canonical (u41.rip + 2 + 2) = true := by
    rw [jump]
    exact canonicalAt e (by rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  have taken : u45 = {u41 with rip := u41.rip+2+2} := by
    have flag : Cc.e.eval u41.flags = true := testZero _ zero
    simp only [u45,op7402,flag,if_true,Cpu.setRipChecked,canon]
  have p45 : At a u45 (resumeOffset k + 6) := by
    rw [taken]
    exact ⟨jump,p41.live,p41.frame⟩
  have sp45 : u45.regs.rsp = s.regs.rsp := by rw [taken];rfl
  have mem45 : u45.mem = s.mem := by rw [taken];rfl
  have regs45 : u45.regs = s.regs := by rw [taken];rfl
  have ambient45 : Quic.HeapFree.X86_64.ambient u45 = Quic.HeapFree.X86_64.ambient s := by rw [taken];rfl
  let u50 := op488b7c2438 u45
  have r45 := resumeAt6 e p45
  have p50 : At a u50 (resumeOffset k + 11) := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.rip + BitVec.ofNat 64 5 = _
    rw [p45.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u55 := op488d742448 u50
  have r50 := resumeAt11 e p50
  have p55 : At a u55 (resumeOffset k + 16) := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.rip + BitVec.ofNat 64 5 = _
    rw [p50.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u60 := op488b542440 u55
  have r55 := resumeAt16 e p55
  have p60 : At a u60 (resumeOffset k + 21) := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.rip + BitVec.ofNat 64 5 = _
    rw [p55.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u63 := op4889d1 u60
  have r60 := resumeAt21 e p60
  have p63 : At a u63 (resumeOffset k + 24) := by
    refine ⟨?_,p60.live,p60.frame⟩
    change u60.rip + BitVec.ofNat 64 3 = _
    rw [p60.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r39.append (r41.append (r45.append (r50.append (r55.append (r60)))))
  have dst : u45.mem.readSize .q (u45.regs.rsp+56) = dest a.b off := by
    rw [mem45,sp45,← cursor,read_word _ _ h.cursor.fit,h.cursor.value]
  have count : u45.mem.readSize .q (u45.regs.rsp+64) = BitVec.ofNat 64 (TPInt.encode key v).length := by
    rw [mem45,sp45,← out,read_word _ _ h.count.fit,h.count.value]

  rw [resumeCopy] at p63
  have mem : bytes u63.mem = bytes s.mem := congrArg bytes mem45
  have wireData := h.wire
  rw [← mem] at wireData
  have src : u63.regs.rsi = field os.profile a.b 40 := by
    change u45.regs.rsp + 72 = _
    rw [sp45,wire]
  obtain ⟨u,run2,c⟩ := copyBytes e wireData fit p63 dst src count (sp45.trans sp)
    ((congrArg Prod.fst ambient45).trans df)
  have path : Runs a (enterLog os.profile a.b k) s u63 := by
    have ea : u55.regs.rsp = s.regs.rsp := sp45
    simp [observe,p39.pc,p41.pc,p45.pc,p50.pc,p55.pc,p60.pc,Ea.addr,Ea.offset,Regs.get,
      List.cons_append,List.nil_append,ea,sp45] at run
    rw [enterLog,cursor,out]
    exact run
  have data := c.data
  rw [mem] at data
  refine ⟨u,path.append run2,c.pc,data,c.dst,c.sp,c.ambient.trans ambient45,?_⟩
  intro j hj
  refine (c.kept j hj).trans (Eq.trans ?_ (congrArg (fun r : Regs => r.get j) regs45))
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPWrite.X86_64
