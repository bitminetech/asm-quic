import Expected.QuicDerTakeBaseline

namespace Quic.DerTake
open Quic.Baseline
open Quic.DerNext (byte)
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun l s t => m.status t = (results (m.key l s)).1)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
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
  have commits : Results m fun l s t => m.status t = 0 ↔ ((results (m.key l s)).2).isSome := by
    intro l s t h run
    rw [status l s t h run]
    unfold results outcome
    split <;> simp
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s := by
    intro l s t h run fail
    have wr := (output l s t h run).1
    have empty : (results (m.key l s)).2 = none := by
      cases r : (results (m.key l s)).2 with
      | none => rfl
      | some v => exact (fail ((commits l s t h run).2 (by rw [r]; rfl))).elim
    simpa [empty] using wr
  have independent : Independent m := by
    intro l s t l' s' t' h h' eq run run' v want j hj
    have hw := (output l s t h run).1
    have hw' := (output l' s' t' h' run').1
    rw [want] at hw
    rw [← eq, want] at hw'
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

private theorem byteList (l : List UInt8) (j : Nat) (h : j < l.length) :
    byte ⟨l.toArray⟩ j = l[j] := by
  change (if hj : j < l.length then some (l[j]'hj) else none).getD 0 = _
  simp [h]

theorem slice_get (read : Address → BitVec 8) (p : Address) (n j : Nat) (hj : j < n) :
    byte ⟨(slice read p n).toArray⟩ j = UInt8.ofBitVec (read (address p j)) := by
  rw [byteList _ _ (by rw [slice_length]; exact hj)]
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp [slice, address]
    | succ j =>
      have addr : address (p + 1) j = address p (j + 1) := by
        unfold address
        rw [BitVec.ofNat_add]
        bv_omega
      rw [← addr]
      exact ih _ _ (by omega)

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
  | .emptyHeader => 0
  | .zeroTag | .highTag | .tagMismatch | .badLength | .short _ | .missingOne | .missingTwo => 2
  | .nonminimalOne | .longOne _ | .leadingZero => 3
  | .longTwo _ => 4

theorem route_extent (b : ByteArray) (tag : UInt64) : (route b tag).minExtent ≤ b.size := by
  dsimp only [route]
  repeat first | split | (simp only [Route.minExtent]; omega)

def ApprovedSite (profile : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Prop :=
  site.1 ∈ offsets ∧ site.1 < imageExtent profile ∧
  match site.2 with
  | .der i => i < r.minExtent
  | .output i => i < 3
  | .returnWord => profile.stack = 8
  | .none | .count | .tag => True

instance (p : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Decidable (ApprovedSite p offsets r site) := by
  unfold ApprovedSite
  cases site.2 <;> infer_instance

theorem approved_observation {profile : Profile} {offsets : List Nat}
    (p : Public) (g : EntryGeometry profile p) (loc : Nat × Location)
    (approved : ApprovedSite profile offsets (route ⟨p.bytes.toArray⟩ p.expectedTag) loc) :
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
    | tag => exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    | count => exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
    | returnWord =>
      apply Or.inr
      apply Or.inr
      apply Or.inr
      change p.stack.toNat ≤ p.stack.toNat ∧ p.stack.toNat + 8 ≤ p.stack.toNat + profile.stack
      rw [show profile.stack = 8 from location]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | der i =>
      have size := route_extent ⟨p.bytes.toArray⟩ p.expectedTag
      have bound : i < (route ⟨p.bytes.toArray⟩ p.expectedTag).minExtent := location
      have extent : (⟨p.bytes.toArray⟩ : ByteArray).size = p.bytes.length := by
        simp [ByteArray.size]
      have hi := address_nat_inside p.span p.bytes.length i g.spanValid (by omega)
      apply Or.inr
      apply Or.inr
      apply Or.inl
      change p.span.toNat ≤ (address p.span i).toNat ∧
        (address p.span i).toNat + 1 ≤ p.span.toNat + p.bytes.length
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

end Quic.DerTake
