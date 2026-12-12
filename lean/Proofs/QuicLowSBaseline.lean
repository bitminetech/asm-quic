import Expected.QuicLowSBaseline

namespace Quic.LowS

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open EthLib.Base.ByteOrder

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun l s _ t => m.status t = (reference (m.key l s).bytes).1)
    (output : Output m) (footprint : TraceFootprint m)
    (rollback : Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s)
    (abi : Results m fun l s _ t => m.abi l s t)
    (bounded : Bounded m) (exactTrace : PublicTrace m) (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have capacity : Results m fun _ _ _ t => m.status t ≠ 1 := by
    intro l s trace t h run
    rw [status l s trace t h run]
    unfold reference
    split <;> simp_all
  have commits : Results m fun l s _ t => m.status t = 0 ↔
      (normalize (ofBE (m.key l s).bytes.toList)).isSome := by
    intro l s trace t h run
    rw [status l s trace t h run]
    unfold reference
    split <;> simp_all
  have independent : Independent m := by
    intro l s trace t l' s' trace' t' h h' pub run run'
    rw [(output l s trace t h run).1, (output l' s' trace' t' h' run').1, pub]
  have timing : PublicTiming m := by
    intro charge l s trace t l' s' trace' t' h h' pub run run'
    rw [exactTrace l s trace t l' s' trace' t' h h' pub run run']
  exact ⟨status, capacity, output, independent, rollback, commits,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, exactTrace, exactTrace, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

theorem address_nat_inside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (address base i).toNat = base.toNat + i := by
  change base.toNat + size ≤ 2^64 at valid
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem address_inside (base : Address) (size i : Nat) (valid : (region base size).Valid)
    (h : i < size) : (region base size).Contains (address base i) := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat < base.toNat + size
  rw [address_nat_inside base size i valid h]
  omega

theorem access_inside (base : Address) (size i width : Nat)
    (valid : (region base size).Valid) (positive : 0 < width) (h : i + width ≤ size) :
    Inside (region base size) (address base i) width := by
  change base.toNat ≤ (address base i).toNat ∧ (address base i).toNat + width ≤ base.toNat + size
  rw [address_nat_inside base size i valid (by omega)]
  omega

end Quic.LowS
