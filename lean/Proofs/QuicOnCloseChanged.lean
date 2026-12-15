import Proofs.QuicOnClosePatch
namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member disp)
variable {p : Profile} {c : Data p}
set_option maxHeartbeats 1800000

def Delta (c : Data p) (x : Address) :=
  c.closeStack.Contains x ∨ ∃ a v, (a,v) ∈ changes c ∧ ∃ i, i < 8 ∧ x = atByte a i

theorem Allows.delta (h : Loans c) {a : Address} (ok : Allows c a) (i : Nat) (hi : i < 8) :
    Delta c (atByte a i) := by
  rcases ok with ⟨v,e⟩|temp
  · exact .inr ⟨a,v,e,i,hi,rfl⟩
  · exact .inl (temp.byte h i hi)

theorem listedFlag (yes : c.active) {x : Address} (hit : c.changed.Contains x) : Delta c x := by
  obtain ⟨v,mem⟩ := flagListed yes
  change c.flagAddr.toNat ≤ x.toNat ∧ x.toNat < c.flagAddr.toNat + 8 at hit
  let j := x.toNat - c.flagAddr.toNat
  refine .inr ⟨_,_,mem,j,by unfold j;omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [disp (by unfold j;omega)]
  unfold j;omega

theorem Delta.area (yes : c.active) {x : Address} (hit : Delta c x) :
    c.targetSlot.Contains x ∨ c.closeStack.Contains x := by
  rcases hit with h|⟨a,v,mem,i,hi,rfl⟩
  · exact .inr h
  · exact .inl (slotByte yes mem i hi)

theorem Delta.touched (yes : c.active) {x : Address} (hit : Delta c x) : c.touched x :=
  .inr ⟨yes,(hit.area yes).symm⟩

theorem Loans.noDelta (h : Loans c) (yes : c.active) {r : Region} (mem : r ∈ c.texts)
    {x : Address} (addr : r.Contains x) : ¬ Delta c x := by
  intro d
  rcases d.area yes with a|b
  · exact (h.text _ mem).2.2.2.1 _ ((slotFit c yes.1).1.sub a) addr
  · exact h.deepCode _ mem _ (h.closeIn.sub b) addr

theorem Loans.savedLocal (h : Loans c) (yes : c.active) {i : Nat} (hi : i+8 ≤ ownSize p)
    (j : Nat) (hj : j < 8) : ¬ Delta c (atByte (atByte c.base i) j) := by
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have mem := h.localRead (i := i+j) (n := 1) (by omega)
  intro d
  rcases d.area yes with slot|stack
  · exact h.data.2 _ ⟨mem.1,mem.2⟩ ((slotFit c yes.1).1.sub slot)
  · have bound := h.closeFit
    have top := h.stack
    have pos := h.baseNat
    simp only [Data.stack] at top
    have outside : (atByte c.base (i+j)).toNat < c.closeStack.base.toNat + closeDepth p := stack.2
    rw [disp (by omega)] at outside
    omega

end Quic.OnClose
