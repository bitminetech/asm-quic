import Expected.QuicExtUnderstoodBaseline

namespace Quic.ExtUnderstood
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
    (exactTrace : ∀ l s t trace, m.entry l s → m.run l s trace t → trace = m.trace (m.key l s))
    (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t h run failed => False.elim (failed (status l s t h run))
  have independent : Independent m := by
    intro l s t l' s' t' h h' eq run run'
    exact (output l s t h run).1.trans <| (congrArg (fun p => (reference p.bytes).2) eq).trans <|
      (output l' s' t' h' run').1.symm
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s t trace h run).trans <| (congrArg m.trace eq).trans <|
      (exactTrace l' s' t' trace' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  exact ⟨status, status, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, traceEqual, traceEqual, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

end Quic.ExtUnderstood

namespace Quic.ExtUnderstood
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem slice_length (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

theorem route_length (bs : List UInt8) (h : route bs ≠ .wrongLength) : bs.length = 3 := by
  match bs with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact False.elim (h rfl)
  | [_, _, _] => rfl

theorem wrong_length (bs : List UInt8) (h : bs.length ≠ 3) :
    route bs = .wrongLength ∧ (reference bs).2 = 0 := by
  match bs with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact ⟨rfl, by simp [reference, understood]⟩
  | [_, _, _] => exact False.elim (h rfl)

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

def ApprovedSite (profile : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Prop :=
  site.1 ∈ offsets ∧ site.1 < imageExtent profile ∧
  match site.2 with
  | .oid i => i < 3 ∧ r ≠ .wrongLength
  | .returnWord => profile.stack = 8
  | _ => True

instance (p : Profile) (offsets : List Nat) (r : Route) (site : Nat × Location) :
    Decidable (ApprovedSite p offsets r site) := by
  unfold ApprovedSite
  cases site.2 <;> infer_instance

theorem approved_observation {profile : Profile} {offsets : List Nat}
    (p : Public) (g : EntryGeometry profile p) (loc : Nat × Location)
    (approved : ApprovedSite profile offsets (route p.bytes) loc) :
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
    | oid i =>
      obtain ⟨inShort, notWrong⟩ := location
      have size := route_length p.bytes notWrong
      have hi := address_nat_inside p.span p.bytes.length i g.spanValid (by omega)
      apply Or.inr
      apply Or.inl
      change p.span.toNat ≤ (address p.span i).toNat ∧
        (address p.span i).toNat + 1 ≤ p.span.toNat + p.bytes.length
      omega
  · rcases loc with ⟨offset, place⟩
    cases place <;> first | trivial | exact ⟨Nat.le_refl _, Nat.le_refl _⟩

end Quic.ExtUnderstood

namespace Quic.ExtUnderstood

def route3 (a b c : BitVec 8) : Route :=
  if a ≠ 0x55 then .wrongFirst
  else if b ≠ 0x1d then .wrongSecond
  else if 37 < c.toNat then .highSuffix else .mask

theorem route_three (a b c : BitVec 8) :
    route [UInt8.ofBitVec a, UInt8.ofBitVec b, UInt8.ofBitVec c] = route3 a b c := by
  simp [route, route3, ← UInt8.toBitVec_inj, UInt8.toNat]
  rfl

theorem slice_three (read : Baseline.Address → BitVec 8) (p : Baseline.Address) :
    slice read p 3 =
      [UInt8.ofBitVec (read p), UInt8.ofBitVec (read (address p 1)),
      UInt8.ofBitVec (read (address p 2))] := by
  have a : p + 1#64 + 1#64 = address p 2 := by unfold address; bv_omega
  have byte (v : BitVec 8) : UInt8.ofNat v.toNat = UInt8.ofBitVec v := by
    apply UInt8.toBitVec_inj.mp
    simp
  change [UInt8.ofNat (read p).toNat, UInt8.ofNat (read (p+1#64)).toNat,
    UInt8.ofNat (read (p+1#64+1#64)).toNat] = _
  rw [a]
  simp only [byte]
  rfl

end Quic.ExtUnderstood
