import Expected.QuicDerIntGetBaseline
import Proofs.QuicDerIntGetReference

namespace Quic.DerIntGet

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem address_add (b : Address) (i j : Nat) :
    address (address b i) j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address_zero (b : Address) : address b 0 = b := by simp [address]

theorem add_toNat (b : Address) {n i : Nat} (h : (region b n).Valid)
    (hi : i < n) : (address b i).toNat = b.toNat + i := by
  change b.toNat + n ≤ 2^64 at h
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem inside_of_index (b : Address) {n i w : Nat}
    (h : (region b n).Valid) (hw : i + w ≤ n) (hp : 0 < w) :
    Inside (region b n) (address b i) w := by
  change b.toNat ≤ (address b i).toNat ∧ (address b i).toNat+w ≤ b.toNat+n
  rw [add_toNat b h (by omega)]
  omega

theorem contains_of_index (b : Address) {n i : Nat} (h : (region b n).Valid)
    (hi : i < n) : (region b n).Contains (address b i) := by
  have a := inside_of_index b h (i := i) (w := 1) (by omega) (by decide)
  exact ⟨a.1, by have := a.2; omega⟩

theorem contains_mono {b a : Address} {n m : Nat} (h : n ≤ m)
    (ha : (region b n).Contains a) : (region b m).Contains a := by
  have ⟨l, u⟩ := ha
  exact ⟨l, by change a.toNat < b.toNat + m; change a.toNat < b.toNat + n at u; omega⟩

theorem valid_mono {b : Address} {n m : Nat} (h : n ≤ m)
    (hv : (region b m).Valid) : (region b n).Valid := by
  change b.toNat + n ≤ 2^64
  change b.toNat + m ≤ 2^64 at hv
  omega

theorem slice_length (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by simp [slice]

theorem slice_get (read : Address → BitVec 8) (p : Address) (n i : Nat) (hi : i < n) :
    (slice read p n)[i]'(by simpa [slice] using hi) =
      UInt8.ofBitVec (read (address p i)) := by
  simp [slice]

theorem canonicalResult (p : Public) (v : Result) (bytes : List UInt8)
    (hv : (result p).2 = some v) (hb : v.magnitude = some bytes) :
    CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next - p.start) := by
  unfold result reference at hv
  split at hv
  · contradiction
  · split at hv
    · simp only [Option.some.injEq] at hv; subst v; simp at hb
    · rename_i used magnitude hp
      simp only [Option.some.injEq] at hv
      subst v
      simp only [Option.some.injEq] at hb
      subst bytes
      simpa using parse_canonical hp

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun l s _ t => (m.status t).toNat = (result (m.key l s)).1)
    (output : Output m) (footprint : Footprint m)
    (abi : Results m fun l s _ t => m.abi l s t)
    (bounded : Bounded m) (trace : PublicTrace m) (interact : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have capacity : Results m fun l s _ t =>
      m.status t = 1 ↔ (m.key l s).nextCapacity < 8 ∨ (m.key l s).magnitudeCapacity < 32 := by
    intro l s es t he hr
    rw [← BitVec.toNat_inj, status l s es t he hr]
    unfold result reference
    split <;> try simp_all
    split <;> simp_all
  have commits : Results m fun l s _ t => m.status t = 0 ↔ ((result (m.key l s)).2).isSome := by
    intro l s es t he hr
    rw [← BitVec.toNat_inj, status l s es t he hr]
    unfold result reference
    split <;> try simp_all
    split <;> simp_all
  have rollback : Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s := by
    intro l s es t he hr fail
    have empty : (result (m.key l s)).2 = none := by
      cases r : (result (m.key l s)).2 with
      | none => rfl
      | some v => exact (fail ((commits l s es t he hr).2 (by rw [r]; rfl))).elim
    funext a
    exact (output l s es t he hr).2.1 a (by simp [Published, empty])
  have independent : Independent m := by
    intro l s es t l' s' es' t' h h' eq run run'
    have w := (output l s es t h run).1
    have w' := (output l' s' es' t' h' run').1
    rw [← eq] at w'
    dsimp only

    cases hr : (result (m.key l s)).2 with
    | none => trivial
    | some v =>
      rw [hr] at w w'

      change _ ∧ _ at w w'
      refine ⟨w.1.trans w'.1.symm, ?_⟩
      cases hv : v.magnitude with
      | none => simp
      | some bytes =>
        rw [hv] at w w'
        exact fun _ => w.2.1.trans w'.2.1.symm
  have timing : PublicTiming m := by
    intro charge l s es t l' s' es' t' h h' eq run run'
    rw [trace l s es t l' s' es' t' h h' eq run run']
  exact ⟨status, capacity, output, independent, rollback, commits, footprint,
    ⟨footprint, interact⟩, ⟨bounded, interact⟩, interact, interact, interact, interact, interact,
    ⟨loading, abi⟩, ⟨footprint, interact⟩, interact, bounded, ⟨bounded, interact⟩,
    output, trace, trace, timing, output, timing, interact, ⟨rollback, interact⟩, interact, interact⟩

end Quic.DerIntGet
