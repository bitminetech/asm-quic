import Proofs.QuicAckFrameARM64Core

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


variable {x : Input} {i n : Nat}
def testLog (b : Buffers) : List Event :=
  [⟨b.entry + 20,4,[]⟩,
   ⟨b.entry + 24,4,[]⟩,
   ⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 36,4,[]⟩,
   ⟨b.entry + 40,4,[(.read,b.request,8)]⟩,
   ⟨b.entry + 44,4,[]⟩,
   ⟨b.entry + 48,4,[]⟩,
   ⟨b.entry + 52,4,[]⟩]

structure Tested (a : Invocation os) (x : Input) (s : State) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : reg s 21 = rangeAt a.b 0
  space : reg s 0 = a.b.space
  start : reg s 9 = BitVec.ofNat 64 x.start
  roomEq : reg s 10 = BitVec.ofNat 64 (room x)
  flag : ConditionHolds .CC s.pstate = decide (room x < 40)

theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega


structure SetUp (a : Invocation os) (s : State) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : reg s 21 = rangeAt a.b 0
  space : reg s 0 = a.b.space
  request : reg s 1 = a.b.request

theorem setup (e : Loaded l a) (q : Pushed a s 8 20) :
    ∃ t, Runs a [⟨a.b.entry + 20,4,[]⟩,⟨a.b.entry + 24,4,[]⟩,⟨a.b.entry + 28,4,[]⟩,⟨a.b.entry + 32,4,[]⟩,⟨a.b.entry + 36,4,[]⟩] s t ∧
      At a t 40 ∧ SetUp a t := by
  have p5 := q.atPC
  have space : reg s 0 = a.b.space := (q.kept 0 (by decide)).trans e.space
  have request : reg s 1 = a.b.request := (q.kept 1 (by decide)).trans e.request
  have state : reg s 2 = a.b.state := (q.kept 2 (by decide)).trans e.state
  have answer : reg s 3 = a.b.answer := (q.kept 3 (by decide)).trans e.answer
  let u6 := opd100c3ff s
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,p5.live,p5.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u7 := opaa0203f3 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.pc + BitVec.ofNat 64 4 = _
    rw [p6.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u8 := opaa0103f4 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.pc + BitVec.ofNat 64 4 = _
    rw [p7.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u9 := op91014015 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + BitVec.ofNat 64 4 = _
    rw [p8.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u10 := opaa0303f6 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + BitVec.ofNat 64 4 = _
    rw [p9.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r5.append (r6.append (r7.append (r8.append (r9))))
  have slot : reg u10 21 = rangeAt a.b 0 := by
    change reg s 0 + 80 = _
    rw [space];rfl
  refine ⟨u10,run,p10,⟨fun j hj => q.saving.words j (Nat.zero_le _) hj,
    ?_,state,request,answer,q.vector,?_⟩,q.saving.view,slot,space,request⟩
  · change s.sp - 48 = _
    rw [q.sp,← frame_eq _ os,frameBase,saveBase,buffers];bv_omega
  · intro j hj
    refine Eq.trans ?_ (q.kept j (by rcases hj with rfl|h <;> bv_omega))
    change ((((s.regs.write 19 _).write 20 _).write 21 _).write 22 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 19 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 20 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 21 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 22 by rcases hj with rfl|q <;> bv_omega)]

theorem measure (e : Loaded l a) (h : Inputs a.b (original a) x) (q : SetUp a s)
    (p10 : At a s 40) :
    ∃ t, Runs a [⟨a.b.entry + 40,4,[(.read,a.b.request,8)]⟩,⟨a.b.entry + 44,4,[]⟩,⟨a.b.entry + 48,4,[]⟩,⟨a.b.entry + 52,4,[]⟩] s t ∧
      At a t 56 ∧ Tested a x t := by
  have g := e.geometry
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p10.frame.outside y hy
  have w := h.startWord g stable
  have request := q.request
  have ptr : a.b.request + 0 = reg s 1 := by rw [request];exact BitVec.add_zero _
  have read : s.mem.canRead (reg s 1) 8 = true := by
    rw [← ptr]
    exact Framed.read e p10.frame _ _ w.scope
  have start : s.mem.read64 (reg s 1) = BitVec.ofNat 64 x.start := by
    rw [← ptr,read_word _ _ w.fit,w.value]
  let u11 := opf9400029 s
  have r10 := site10 e p10 read
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p10.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u12 := opd280940a u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + BitVec.ofNat 64 4 = _
    rw [p11.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u13 := opcb09014a u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.pc + BitVec.ofNat 64 4 = _
    rw [p12.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u14 := opf100a15f u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.pc + BitVec.ofNat 64 4 = _
    rw [p13.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r10.append (r11.append (r12.append (r13)))
  have room' : reg u14 10 = BitVec.ofNat 64 (room x) := by
    change (1184 : Address) - s.mem.read64 (reg s 1) = _
    rw [start,roomValue h.valid]
  refine ⟨u14,?_,p14,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,
    q.core.vector,?_⟩,q.view,q.slot,q.space,start,room',?_⟩
  · simp only [observe,request] at run
    exact run
  · intro j hj
    refine Eq.trans ?_ (q.core.fixed j hj)
    change (((s.regs.write 9 _).write 10 _).write 10 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 9 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 10 by rcases hj with rfl|q <;> bv_omega)]
  · change ConditionHolds .CC (AddWithCarry64 (reg u14 10) (~~~(40 : Address)) true).2 = _
    rw [compareCC,room',roomNat]
    rfl


theorem test (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Pushed a s 8 20) :
    ∃ t, Runs a (testLog a.b) s t ∧ At a t 56 ∧ Tested a x t := by
  obtain ⟨u,head,p,r⟩ := setup e q
  obtain ⟨t,tail,pos,c⟩ := measure e h r p
  exact ⟨t,head.append tail,pos,c⟩

end Quic.AckFrame.ARM64
