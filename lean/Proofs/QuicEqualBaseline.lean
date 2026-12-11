import Expected.QuicEqualBaseline

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

theorem addressToNat (base : Address) (index : Nat)
    (fit : base.toNat + index < 2^64) : (address base index).toNat = base.toNat + index := by
  simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt fit]

theorem within (base : Address) (count index width : Nat) (valid : (region base count).Valid)
    (small : index < count) (fits : index + width ≤ count) :
    InsideAccess (region base count) (address base index) width := by
  have bound : base.toNat + count ≤ 2^64 := valid
  have eval := addressToNat base index (by omega)
  change base.toNat ≤ (address base index).toNat ∧ (address base index).toNat + width ≤ base.toNat + count
  rw [eval]
  omega

theorem permitsBase (base : Address) (width : Nat) : InsideAccess (region base width) base width := by
  simp [InsideAccess, region]

theorem separated (a b : Address) (aSize bSize : Nat)
    (validA : (region a aSize).Valid) (validB : (region b bSize).Valid)
    (disjoint : (region a aSize).Disjoint (region b bSize))
    (i j : Nat) (smallA : i < aSize) (smallB : j < bSize) :
    address a i ≠ address b j := by
  have ha : a.toNat + aSize ≤ 2^64 := validA
  have hb : b.toNat + bSize ≤ 2^64 := validB
  obtain ha' := addressToNat a i (by omega)
  obtain hb' := addressToNat b j (by omega)
  intro eq
  apply disjoint (address a i)
  · change a.toNat ≤ (address a i).toNat ∧ (address a i).toNat < a.toNat + aSize
    rw [ha']
    omega
  · rw [eq]
    change b.toNat ≤ (address b j).toNat ∧ (address b j).toNat < b.toNat + bSize
    rw [hb']
    omega

theorem completed {p} (m : Machine p)
    (status : Status m) (spec : Spec m) (footprint : Footprint m) (leases : CoveredLeases m)
    (frame : Results m fun load before _ after => m.frame load before after ∧ m.returned load before after)
    (finite : Retires m) (paired : Paired m Eq)
    (disclosure : Results m fun load before _ after => m.disclosure load before after)
    (effects : NoEffects m) : Equal (requirements m) := by
  have loading : LoadPreserved p := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ before _ after => m.status after ≠ 0 → m.bytes before = m.bytes after := by
    intro l s t u entry run failure
    exact (failure (status l s t u entry run)).elim
  have timing' : ∀ cost, Paired m (fun a b => timing cost a = timing cost b) := by
    intro cost l s t u l' s' t' u' e e' r r' publicKey
    exact congrArg (timing cost) (paired l s t u l' s' t' u' e e' r r' publicKey)
  exact ⟨status, status, spec, spec, rollback, rollback, ⟨footprint, leases⟩, ⟨⟨footprint, leases⟩, effects⟩,
    ⟨finite, effects⟩, effects, effects, effects, effects, effects, ⟨loading, frame⟩,
    ⟨⟨footprint, leases⟩, effects⟩, effects, finite, ⟨finite, effects⟩,
    disclosure, paired, paired, timing', disclosure, timing', effects, ⟨rollback, effects⟩, effects, effects⟩

end Quic.Equal.Registered
