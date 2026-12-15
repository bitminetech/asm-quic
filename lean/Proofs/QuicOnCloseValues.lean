import Proofs.QuicOnCloseSites

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member disp)
open Quic.PTOPeriodUncapped (extent connectionSize)
variable {p : Profile} {c : Data p}
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def StableWord (d : Data p) (a : Address) :=
  ∀ i, i < 8 → (d.d.b.ram.Contains (atByte a i) ∨ d.input.Contains (atByte a i)) ∧
    ¬ d.writable (atByte a i)

theorem Loans.slotWord (h : Loans c) (yes : c.active) (off : Nat)
    (bound : off+8 ≤ 2520) (away : off+8 ≤ 72 ∨ 80 ≤ off) :
    StableWord c (atByte c.conn off) := by
  intro i hi
  have fit := (slotFit c yes.1).1
  have mem := fit.sub (member (r := c.targetSlot) (i := off + i) fit.1 (by change off + i < 2520;omega))
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  refine ⟨.inl mem,?_⟩
  rintro (bad|⟨_,bad⟩)
  · exact h.cleanRAM mem bad
  · have extent : c.conn.toNat + 2520 ≤ 2^64 := fit.1
    change (atByte c.conn 72).toNat ≤ (atByte c.conn (off + i)).toNat ∧
      (atByte c.conn (off + i)).toNat < (atByte c.conn 72).toNat + 8 at bad
    rw [disp (by omega),disp (by omega)] at bad
    omega

theorem Loans.codeValue (h : Loans c) : StableWord c c.codeWord := by
  intro i hi
  have mem := member (r := c.input) h.event (i := 24 + i) (by simp [Data.input,c.size];omega)
  have addr : atByte c.codeWord i = atByte c.event (24 + i) := by
    change atByte (atByte c.event 24) i = _
    unfold atByte;rw [BitVec.add_assoc,← BitVec.ofNat_add]
  rw [addr]
  refine ⟨.inr mem,?_⟩
  rintro (bad|⟨yes,bad⟩)
  · exact h.data.1 _ (h.frameIn.sub bad) mem
  · exact h.eventState _ mem ((flagsFit c yes).1.sub bad)

theorem Loans.nowValue (h : Loans c) (a : Node c) (yes : c.active) : StableWord c c.clock := by
  intro i hi
  have fit : Within ⟨c.clock,8⟩ c.d.b.ram := a.clock
  have mem := fit.sub (member (r := ⟨c.clock,8⟩) fit.1 (i := i) hi)
  refine ⟨.inl mem,?_⟩
  rintro (bad|⟨_,bad⟩)
  · exact h.cleanRAM mem bad
  · have size : c.conn.toNat + 2520 ≤ 2^64 := (slotFit c yes.1).1.1
    change (atByte c.conn 72).toNat ≤ (atByte c.clock i).toNat ∧
      (atByte c.clock i).toNat < (atByte c.conn 72).toNat + 8 at bad
    rw [disp (by omega)] at bad
    let j := (atByte c.clock i).toNat - c.conn.toNat
    have bound : j < 2520 := by unfold j;omega
    apply a.separate yes j bound i hi
    apply BitVec.eq_of_toNat_eq
    change (atByte c.conn j).toNat = (atByte c.clock i).toNat
    rw [disp (by omega)]
    unfold j;omega

theorem arguments (h : Loans c) (a : Node c) (yes : c.active)
    {read current : Address → Address} (old : Projection c read)
    (same : ∀ x, StableWord c x → current x = read x)
    (marked : current c.flagAddr = c.selected.flags ||| 1024)
    (localReason : current c.reason = 1) : Arguments c current := by
  have eq := old.2.2 yes.1
  refine ⟨?_,marked,?_,(same _ h.codeValue).trans old.2.1.symm,localReason,
    (same _ (h.nowValue a yes)).trans old.1.symm,?_,?_,?_⟩
  · exact (same _ (h.slotWord yes 8 (by decide) (by decide))).trans (congrArg Fields.state eq).symm
  · exact (same _ (h.slotWord yes 88 (by decide) (by decide))).trans (congrArg Fields.reason eq).symm
  · exact (same _ (h.slotWord yes 0x8e0 (by decide) (by decide))).trans (congrArg Fields.smooth eq).symm
  · exact (same _ (h.slotWord yes 0x8e8 (by decide) (by decide))).trans (congrArg Fields.variance eq).symm
  · exact (same _ (h.slotWord yes 0x830 (by decide) (by decide))).trans (congrArg Fields.delay eq).symm

theorem Arguments.outcome {read : Address → Address} (a : Arguments c read) (yes : c.active) :
    (ConnClose.outcome read c.conn c.clock c.codeWord c.reason).2 = changes c := by
  unfold ConnClose.outcome ConnClose.stateOffset ConnClose.flagsOffset ConnClose.reasonOffset
    PTOPeriodUncapped.smoothOffset PTOPeriodUncapped.varianceOffset PTOPeriodUncapped.delayOffset
  rw [a.state,a.flags,a.prior,a.error,a.reason,a.clock,a.smooth,a.variance,a.delay,
    changes,resolution,if_neg yes.1]
  change ConnClose.connectionWrites c.conn (request c.selected c.error c.now) = _
  cases request c.selected c.error c.now <;> rfl

theorem unchanged (no : ¬ c.active) : changes c = [] := by
  rw [changes,resolution]
  by_cases yes : c.d.v.answer = 0
  · rw [if_pos yes]
  · have bad : 3 ≤ c.selected.state.toNat := Nat.le_of_not_lt (fun v => no ⟨yes,v⟩)
    simp [request,ConnClose.reference,bad]

end Quic.OnClose
