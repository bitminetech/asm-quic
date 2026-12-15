import Proofs.QuicOnClosePlan
namespace Quic.OnClose

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member disp)
open Quic.PTOPeriodUncapped (extent)
variable {p : Profile} {c : Data p} {xs : List Store}
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def Allows (c : Data p) (a : Address) := (∃ v, (a,v) ∈ changes c) ∨ Temp c a

theorem Plan.permits (h : Plan c xs) (x : Store) (hx : x ∈ xs) : Allows c x.1 :=
  (h.only x hx).imp_left (fun hit => ⟨x.2,hit⟩)

theorem Loans.closeAligned (h : Loans c) : c.closeStack.base.toNat % 8 = 0 := by
  have eq := h.closeFit
  have a := c.d.valid.aligned.2.2
  have b := h.baseNat
  have widths : (p.stack = 0 ∧ (c.d.b.stack p).size = 16 ∨
      p.stack = 0 ∧ (c.d.b.stack p).size = 32 ∨ p.stack = 8 ∧ (c.d.b.stack p).size = 24) := by
    cases p <;> simp [Lookup.Buffers.stack,Lookup.owned,Put24.Contract.Profile.stack] <;> decide
  unfold closeDepth at eq
  omega

theorem slotByte (yes : c.active) {x : Store} (hit : x ∈ changes c)
    (i : Nat) (hi : i < 8) : c.targetSlot.Contains (atByte x.1 i) := by
  obtain ⟨j,hj,pos⟩ := slotLocation yes hit
  rw [pos]
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.targetSlot) (slotFit c yes.1).1.1 (i := 8*j + i)
    (by change 8*j + i < 2520;omega)

theorem Temp.byte (h : Loans c) {a : Address} (x : Temp c a)
    (i : Nat) (hi : i < 8) : c.closeStack.Contains (atByte a i) := by
  obtain ⟨j,hj,pos⟩ := x
  rw [pos]
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.closeStack) h.closeIn.1 (i := 8*j + i)
    (by change 8*j + i < 48+p.stack;omega)

theorem Allows.byte (h : Loans c) (yes : c.active) {a : Address} (x : Allows c a)
    (i : Nat) (hi : i < 8) :
    c.targetSlot.Contains (atByte a i) ∨ c.closeStack.Contains (atByte a i) := by
  rcases x with ⟨v,hit⟩|hit
  · exact .inl (slotByte yes hit i hi)
  · exact .inr (hit.byte h i hi)

theorem Allows.ext (h : Loans c) (yes : c.active) {a : Address} (x : Allows c a) : extent a 8 := by
  rcases x with ⟨v,hit⟩|hit
  · obtain ⟨j,hj,pos⟩ := slotLocation yes hit
    change a = _ at pos
    have sz : c.conn.toNat + 2520 ≤ 2^64 := (slotFit c yes.1).1.1
    have al := (slotFit c yes.1).2
    rw [pos,extent,disp (by omega)];omega
  · obtain ⟨j,hj,pos⟩ := hit
    have sz := h.closeFit
    have al := h.closeAligned
    unfold closeDepth at sz
    rw [pos,extent,disp (by omega)];omega

theorem sameBase {a b : Address} (ha : extent a 8) (hb : extent b 8)
    {i j : Nat} (hi : i < 8) (hj : j < 8) (e : atByte a i = atByte b j) : a = b := by
  have eq := congrArg BitVec.toNat e
  unfold extent at ha hb
  rw [disp (by omega),disp (by omega)] at eq
  apply BitVec.eq_of_toNat_eq;omega

end Quic.OnClose
