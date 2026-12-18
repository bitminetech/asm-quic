import Proofs.QuicDerTimeCall
import Expected.QuicDerTimeLayout

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)

variable {p : Profile} {b : Buffers}

theorem Geometry.resumeMember (g : Geometry p b) : (b.code p).Contains (b.resume p) := by
  have h := g.resumeInside
  unfold inside at h
  unfold Region.Contains
  split at h <;> omega

theorem Geometry.resumeOutside (g : Geometry p b) : ¬ (b.parser p).Contains (b.resume p) := by
  have d : (b.code p).Disjoint (b.parser p) :=
    List.pairwise_iff_getElem.mp g.apart 2 3 (by change 2 < 4; decide)
      (by change 3 < 4; decide) (by decide)
  exact d _ g.resumeMember

theorem Geometry.countInside (g : Geometry p b) : inside (b.stack p) (b.stage p) 8 := by
  obtain ⟨_,_,a,c,d,e,_⟩ := g.facts
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + (writable p+p.stack)
  omega

theorem Geometry.fieldWrite (g : Geometry p b) {i : Nat} (hi : i < 6) :
    inside (b.scratch p) (b.field p i) 8 := by
  obtain ⟨_,_,a,c,d,e,_⟩ := g.facts
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + writable p
  rw [g.fieldOffset hi]
  omega

theorem spanAddress (p : Profile) (b : Buffers) (j : Nat) :
    DerDigits.address (b.stage p + 8) j = b.stage p + BitVec.ofNat 64 (8+j) := by
  rw [DerDigits.address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Geometry.spanInside (g : Geometry p b) {j : Nat} (hj : j < 4) :
    inside (b.stack p) (DerDigits.address (b.stage p + 8) j) 1 := by
  obtain ⟨_,_,a,c,d,e,_⟩ := g.facts
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + (writable p+p.stack)
  rw [spanAddress,g.stageOffset (by omega)]
  omega

theorem Geometry.spanBorrow (g : Geometry p b) {i : Nat} (hi : i < 6)
    {bs : List UInt8} (len : bs.length ≤ 4) {r : Address → Prop}
    (can : ∀ v, inside (b.stack p) v 1 → r v) :
    DerDigits.SpanBorrow (fieldKey p b i bs) r := by
  have h := g.fieldCall hi bs len
  refine ⟨bs.length, Nat.le_refl _,h.spanValid,h.separatedSpan,?_⟩
  intro j hj
  exact can _ (g.spanInside (by omega))

theorem Geometry.fieldByte (g : Geometry p b) {i : Nat} (hi : i < 6)
    {j : Nat} (hj : j < 8) : (b.field p i + BitVec.ofNat 64 j).toNat =
      (b.stage p).toNat + (16 + i*8) + j := by
  have h := g.fieldOffset hi
  have m := g.facts.stop
  have l := b.sp.isLt
  rw [BitVec.toNat_add,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

end Quic.DerTime.Registered
