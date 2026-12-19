import Proofs.QuicAckFrameX86Loop

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {off : Nat}

theorem canonicalAt (e : Loaded l a) {i : Nat} (hi : i < 628) :
    canonical (a.b.entry + BitVec.ofNat 64 i) = true :=
  (e.executable _ (e.geometry.site (d := i) (by rw [size]; exact hi))).2

theorem testZero (s : Cpu) (h : s.regs.rax = 0) : Cc.e.eval (op85c0 s).flags = true := by
  change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = true
  rw [h]
  rfl

def enterLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 39),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 41),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 45),5,[(.read,b.cursor p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 50),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 55),5,[(.read,b.out p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 60),3,[]⟩]

theorem enter (e : Loaded l a) {base : Cpu} (h : Encoded a k v (dest a.b off) base s)
    (df : s.flags.df = false) (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (enterLog os.profile a.b k) s t ∧ Moving a k v off s t 0 := by
  have g := e.geometry
  have p39 := h.position
  have work : a.b.work os.profile = s.regs.rsp + 16 := by
    rw [h.sp];cases os <;> rfl
  have cursor : a.b.cursor os.profile = s.regs.rsp + 48 := by
    rw [Buffers.cursor,work,BitVec.add_assoc];rfl
  have out : a.b.out os.profile = s.regs.rsp + 32 := by
    rw [Buffers.out,work,BitVec.add_assoc];rfl
  have wire : a.b.wire os.profile = s.regs.rsp + 40 := by
    rw [Buffers.wire,work,BitVec.add_assoc];rfl
  let u41 := op85c0 s
  have r39 := putAt39 e p39
  have p41 : At a u41 (putBegin k + 41) := by
    refine ⟨?_,p39.live,p39.frame⟩
    change s.rip + BitVec.ofNat 64 2 = _
    rw [p39.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u45 := op7402 u41
  have r41 := putAt41 e p41

  have jump : u41.rip + 2 + 2 = a.b.entry + BitVec.ofNat 64 (putBegin k + 45) := by
    change u41.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = _
    rw [p41.pc,BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
  have canon : canonical (u41.rip + 2 + 2) = true := by
    rw [jump]
    exact canonicalAt e (by rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  have taken : u45 = {u41 with rip := u41.rip+2+2} := by
    have flag : Cc.e.eval u41.flags = true := testZero _ h.zero
    simp only [u45,op7402,flag,if_true,Cpu.setRipChecked,canon]
  have p45 : At a u45 (putBegin k + 45) := by
    rw [taken]
    exact ⟨jump,p41.live,p41.frame⟩
  have sp45 : u45.regs.rsp = s.regs.rsp := by rw [taken];rfl
  have mem45 : u45.mem = s.mem := by rw [taken];rfl
  have regs45 : u45.regs = s.regs := by rw [taken];rfl
  have ambient45 : Quic.HeapFree.X86_64.ambient u45 = Quic.HeapFree.X86_64.ambient s := by rw [taken];rfl
  let u50 := op488b7c2430 u45
  have r45 := putAt45 e p45
  have p50 : At a u50 (putBegin k + 50) := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.rip + BitVec.ofNat 64 5 = _
    rw [p45.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u55 := op488d742428 u50
  have r50 := putAt50 e p50
  have p55 : At a u55 (putBegin k + 55) := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.rip + BitVec.ofNat 64 5 = _
    rw [p50.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u60 := op488b542420 u55
  have r55 := putAt55 e p55
  have p60 : At a u60 (putBegin k + 60) := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.rip + BitVec.ofNat 64 5 = _
    rw [p55.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u63 := op4889d1 u60
  have r60 := putAt60 e p60
  have p63 : At a u63 (putBegin k + 63) := by
    refine ⟨?_,p60.live,p60.frame⟩
    change u60.rip + BitVec.ofNat 64 3 = _
    rw [p60.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r39.append (r41.append (r45.append (r50.append (r55.append (r60)))))
  have dst : u45.mem.readSize .q (u45.regs.rsp+48) = dest a.b off := by
    rw [mem45,sp45,← cursor,read_word _ _ g.cursorCell.fit,h.cursor]
  have count : u45.mem.readSize .q (u45.regs.rsp+32) = BitVec.ofNat 64 (Varint.encodeList v).length := by
    rw [mem45,sp45,← out,read_word _ _ g.outCell.fit,h.size]

  refine ⟨u63,?_,p63,?_,dst,?_,count,?_,sp45.trans h.sp,ambient45,?_⟩
  · have ea : u55.regs.rsp = s.regs.rsp := sp45
    simp [observe,p39.pc,p41.pc,p45.pc,p50.pc,p55.pc,p60.pc,Ea.addr,Ea.offset,Regs.get,
      List.cons_append,List.nil_append,ea,sp45] at run
    rw [enterLog,cursor,out]
    exact run
  · change Copying _ _ _ (bytes u45.mem) _ _ _
    rw [mem45]
    exact Copying.start h.wire fit
  · change u45.regs.rsp + 40 = a.b.wire os.profile + 0
    rw [sp45,wire];exact (BitVec.add_zero _).symm
  · exact (congrArg Prod.fst ambient45).trans df
  · intro j hj
    refine Eq.trans ?_ (congrArg (fun r : Regs => r.get j) regs45)
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.AckFrame.X86_64
