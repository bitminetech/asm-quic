import Expected.QuicPbKeyBaseline
import Proofs.QuicPbKeyReference

namespace Quic.PbKey
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ s t => m.status t = (results m s).1)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
    (reference : ∀ l s, m.entry l s → results m s = (m.key l s).required)
    (exactTrace : ∀ l s t trace, m.entry l s → m.run l s trace t → trace = m.trace (m.key l s))
    (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have capacity : Results m fun _ _ t => m.status t ≠ 1 := by
    intro l s t h run
    rw [status l s t h run]
    unfold results outcome
    split <;> simp
  have commits : Results m fun l s t => m.status t = 0 ↔ ((results m s).2).isSome := by
    intro l s t h run
    rw [status l s t h run]
    unfold results outcome
    split <;> simp
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s := by
    intro l s t h run fail
    have wr := (output l s t h run).1
    have empty : (results m s).2 = none := by
      cases r : (results m s).2 with
      | none => rfl
      | some v => exact (fail ((commits l s t h run).2 (by rw [r]; rfl))).elim
    simpa [empty] using wr
  have independent : Independent m := by
    intro l s t l' s' t' h h' eq run run' v want j hj
    have hw := (output l s t h run).1
    have hw' := (output l' s' t' h' run').1
    rw [want] at hw
    have agreement : results m s' = results m s := by
      rw [reference l' s' h', reference l s h, eq]
    rw [agreement, want, ← eq] at hw'
    rw [← eq]
    rcases v with ⟨tag, start, stop⟩
    have index : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases index with rfl | rfl | rfl
    · simpa [address] using hw.1.trans hw'.1.symm
    · exact hw.2.1.trans hw'.2.1.symm
    · exact hw.2.2.trans hw'.2.2.symm
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s t trace h run).trans <| (congrArg m.trace eq).trans <|
      (exactTrace l' s' t' trace' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  exact ⟨status, capacity, output, independent, rollback, commits,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, traceEqual, traceEqual, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

theorem slice_length (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

theorem slice_get (read : Address → BitVec 8) (p : Address) (n j : Nat) (hj : j < n) :
    byte (slice read p n) j = UInt8.ofBitVec (read (address p j)) := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [byte, slice, address]
    | succ j =>
      have addr : address (p + 1) j = address p (j + 1) := by
        unfold address
        rw [BitVec.ofNat_add]
        bv_omega
      rw [← addr]
      exact ih _ _ (by omega)

theorem slice_prefix (read : Address → BitVec 8) (p : Address) (n j : Nat) (hj : j < 4) :
    byte (slice read p n) j = byte (slice read p (min n 4)) j := by
  by_cases h : j < n
  · rw [slice_get _ _ _ _ h, slice_get _ _ _ _ (by omega)]
  · simp [byte, List.getElem?_eq_none (by rw [slice_length]; omega : (slice read p n).length ≤ j),
      List.getElem?_eq_none (by rw [slice_length]; omega : (slice read p (min n 4)).length ≤ j)]

theorem reference_slice (read : Address → BitVec 8) (p : Address) (n : Nat) :
    outcome (slice read p n) =
      required n (byte (slice read p (min n 4)) 0) (byte (slice read p (min n 4)) 1)
        (byte (slice read p (min n 4)) 2) (byte (slice read p (min n 4)) 3) := by
  rw [reference_correct]
  unfold headerResult
  rw [slice_length, slice_prefix _ _ _ 0 (by decide), slice_prefix _ _ _ 1 (by decide),
    slice_prefix _ _ _ 2 (by decide), slice_prefix _ _ _ 3 (by decide)]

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

def Route.minExtent : Route → Nat
  | .short => 0
  | _ => 4

theorem route_extent (p : Public) : p.route.minExtent ≤ p.extent := by
  dsimp only [Public.route, route]
  repeat first | split | (simp only [Route.minExtent]; omega)

def ApprovedSite (profile : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Prop :=
  site.1 ∈ offsets ∧ site.1 < imageExtent profile ∧
  match site.2 with
  | .header i => i < r.minExtent
  | .output i => i < 3
  | .returnWord => profile.stack = 8
  | .none | .count => True

instance (p : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Decidable (ApprovedSite p offsets r site) := by
  unfold ApprovedSite
  cases site.2 <;> infer_instance

theorem approved_observation {profile : Profile} {offsets : List Nat}
    (p : Public) (g : EntryGeometry profile p) (loc : Nat × Location)
    (approved : ApprovedSite profile offsets p.route loc) :
    (region p.entry (imageExtent profile)).Contains (observedAt p loc).pc ∧
      AllowsRead profile p (observedAt p loc).read ∧
      AllowsWrite p (observedAt p loc).write ∧
      (observedAt p loc).pc ∈ offsets.map (address p.entry) := by
  obtain ⟨ordinary, code, location⟩ := approved
  have pc : (observedAt p loc).pc = address p.entry loc.1 := by
    rcases loc with ⟨_, place⟩
    cases place <;> rfl
  refine ⟨pc ▸ address_inside p.entry _ _ g.codeValid code, ?_, ?_,
    pc ▸ List.mem_map.mpr ⟨loc.1, ordinary, rfl⟩⟩
  · rcases loc with ⟨offset, place⟩
    cases place with
    | none => trivial
    | output => trivial
    | count => exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    | returnWord =>
      apply Or.inr
      apply Or.inr
      change p.stack.toNat ≤ p.stack.toNat ∧ p.stack.toNat + 8 ≤ p.stack.toNat + profile.stack
      rw [show profile.stack = 8 from location]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | header i =>
      have size := route_extent p
      have bound : i < p.route.minExtent := location
      have hi := address_nat_inside p.span p.extent i g.spanValid (by omega)
      apply Or.inr
      apply Or.inl
      change p.span.toNat ≤ (address p.span i).toNat ∧
        (address p.span i).toNat + 1 ≤ p.span.toNat + p.extent
      omega
  · rcases loc with ⟨offset, place⟩
    cases place with
    | output j =>
      have hj : j < 3 := location
      have hj' := address_nat_inside p.output 24 (8 * j) g.outputValid (by omega)
      change p.output.toNat ≤ (address p.output (8 * j)).toNat ∧
        (address p.output (8 * j)).toNat + 8 ≤ p.output.toNat + 24
      omega
    | _ => trivial

end Quic.PbKey
