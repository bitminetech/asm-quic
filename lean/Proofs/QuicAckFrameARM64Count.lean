import Proofs.QuicAckFrameARM64EntryScope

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

structure Measured (a : Invocation os) (x : Input) (s : State) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : reg s 21 = rangeAt a.b 0
  start : reg s 9 = (BitVec.ofNat 64 x.start)
  values : reg s 23 = (BitVec.ofNat 64 x.rest.length)
  capacity : reg s 10 = (BitVec.ofNat 64 (available x))

  flag : ConditionHolds .LS s.pstate = decide (x.rest.length ≤ available x)

theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := compareCC x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega
def countLog (b : Buffers) : List Event :=
  [⟨b.entry + 60,4,[(.read,b.space+72,8)]⟩,
   ⟨b.entry + 64,4,[]⟩,
   ⟨b.entry + 68,4,[]⟩,
   ⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 76,4,[]⟩]

theorem count (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Tested a x s)
    (p15 : At a s 60) (ok : 40 ≤ room x) :
    ∃ t, Runs a (countLog a.b) s t ∧ At a t 80 ∧ Measured a x t := by
  have w := h.countWord e.geometry (mem := bytes s.mem) (fun y hy => p15.frame.outside y hy)
  have sub : BitVec.ofNat 64 (x.rest.length+1) - 1 = BitVec.ofNat 64 x.rest.length := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  have num : s.mem.read64 (reg s 0+72) = BitVec.ofNat 64 (x.rest.length+1) := by
    rw [q.space,read_word _ _ w.fit,w.value]
  let u16 := opf9402417 s
  have r15 := site15 e p15 (by rw [q.space];exact Framed.read e p15.frame _ _ w.scope)
  have p16 : At a u16 64 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p15.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u17 := opd10006f7 u16
  have r16 := site16 e p16
  have p17 : At a u17 68 := by
    refine ⟨?_,p16.live,p16.frame⟩
    change u16.pc + BitVec.ofNat 64 4 = _
    rw [p16.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u18 := opd100814a u17
  have r17 := site17 e p17
  have p18 : At a u18 72 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change u17.pc + BitVec.ofNat 64 4 = _
    rw [p17.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u19 := opd344fd4a u18
  have r18 := site18 e p18
  have p19 : At a u19 76 := by
    refine ⟨?_,p18.live,p18.frame⟩
    change u18.pc + BitVec.ofNat 64 4 = _
    rw [p18.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u20 := opeb0a02ff u19
  have r19 := site19 e p19
  have p20 : At a u20 80 := by
    refine ⟨?_,p19.live,p19.frame⟩
    change u19.pc + BitVec.ofNat 64 4 = _
    rw [p19.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r15.append (r16.append (r17.append (r18.append (r19))))
  have values : reg u20 23 = BitVec.ofNat 64 x.rest.length := by
    change s.mem.read64 (reg s 0+72) - 1 = _
    rw [num,sub]
  have capacity : reg u20 10 = BitVec.ofNat 64 (available x) := by
    change (reg s 10 - 32) >>> 4 = _
    rw [q.roomEq,availableValue ok]
  refine ⟨u20,?_,p20,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.vector,?_⟩,q.view,q.slot,q.start,values,capacity,?_⟩

  · simp only [observe,q.space] at run
    exact run
  · intro j hj
    refine Eq.trans ?_ (q.core.fixed j hj)
    change ((((s.regs.write 23 _).write 23 _).write 10 _).write 10 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 23 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 10 by rcases hj with rfl|q <;> bv_omega)]

  · change ConditionHolds .LS (AddWithCarry64 (reg u20 23) (~~~(reg u20 10)) true).2 = _
    rw [cmpLS,values,capacity,restNat h.valid,availableNat]

theorem countScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (countLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold countLog
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.countWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
