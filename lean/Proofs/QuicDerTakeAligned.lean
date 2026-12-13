import Expected.QuicDerTakeAligned
import Proofs.QuicDerTakeBaseline

namespace Quic.DerTake

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem offsetNat (base : Address) (n : Nat) (h : base.toNat + n < 2^64) :
    (address base n).toNat = base.toNat + n :=
  address_nat_inside base (n + 1) n (by
    change base.toNat + (n + 1) ≤ 2^64
    omega) (by omega)

theorem addressAdd (base : Address) (i j : Nat) :
    address (address base i) j = address base (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem prefixAway (h : AlignedGeometry p k base offset accessible)
    (i : Nat) (fit : i < prefixSize p + imageExtent p) :
    address k.entry i ≠ k.returnPC := by
  intro eq
  exact h.resumeOutside (eq ▸ address_inside k.entry _ _ h.codeValid fit)

private theorem headSafe (h : AlignedGeometry p k base offset accessible) (e : Access)
    (member : e ∈ alignedHead p k) : AlignedSafe p k e := by
  rw [alignedHead, List.mem_map] at member
  obtain ⟨i, hi, rfl⟩ := member
  have inside : (wholeCode p k).Contains (address k.entry i) :=
    address_inside _ _ _ h.codeValid (by cases p <;> simp_all [prefixSites, prefixSize, imageExtent] <;> omega)
  split
  · refine ⟨inside, Or.inr (Or.inl ?_), trivial⟩
    change k.countPointer.toNat ≤ (address k.countPointer 8).toNat ∧
      (address k.countPointer 8).toNat + 8 ≤ k.countPointer.toNat + 16
    have valid := h.descriptorValid
    change k.countPointer.toNat + 16 ≤ 2^64 at valid
    rw [offsetNat _ _ (by omega)]
    omega
  · exact ⟨inside, trivial, trivial⟩

private theorem bodySafe (h : AlignedGeometry p k base offset accessible) (e : Access)
    (safe : Safe p (suffixKey p k) e) : AlignedSafe p k e := by
  obtain ⟨code, read, write⟩ := safe
  have valid := h.codeValid
  change k.entry.toNat + (prefixSize p + imageExtent p) ≤ 2^64 at valid
  change (address k.entry (prefixSize p)).toNat ≤ e.pc.toNat ∧
    e.pc.toNat < (address k.entry (prefixSize p)).toNat + imageExtent p at code
  have positive : 0 < imageExtent p := by cases p <;> decide
  rw [offsetNat _ _ (by omega)] at code
  refine ⟨?_, ?_, write⟩
  · change k.entry.toNat ≤ e.pc.toNat ∧ e.pc.toNat < k.entry.toNat + (prefixSize p + imageExtent p)
    omega
  · cases definition : e.read with
    | none => trivial
    | some pair =>
      rcases pair with ⟨a,w⟩
      rw [definition] at read
      rcases read with tag | count | span | stack
      · exact Or.inl tag
      · apply Or.inr
        left
        exact ⟨count.1, Nat.le_trans count.2 (by
          change k.countPointer.toNat + 8 ≤ k.countPointer.toNat + 16
          omega)⟩
      · exact Or.inr (Or.inr (Or.inl span))
      · exact Or.inr (Or.inr (Or.inr stack))

theorem alignedEqual {p : Profile} {body : Model p}
    (old : Equal (requirements body)) (safe : body.safe = Safe p)
    (image : List UInt8)
    (entry : Load p → body.State → Prop) (key : Load p → body.State → Public)
    (run : Load p → body.State → List Access → body.State → Prop)
    (abi : Load p → body.State → body.State → Prop)
    (geometry : ∀ l s, entry l s → ∃ base offset accessible,
      AlignedGeometry p (key l s) base offset accessible)
    (compose : ∀ l s, entry l s → ∃ sub mid, body.entry sub mid ∧
      body.key sub mid = suffixKey p (key l s) ∧
      ∀ tail t, body.run sub mid tail t → run l s (alignedHead p (key l s) ++ tail) t)
    (decompose : ∀ l s events t, entry l s → run l s events t →
      ∃ sub mid tail, body.entry sub mid ∧
        body.key sub mid = suffixKey p (key l s) ∧
        body.run sub mid tail t ∧ events = alignedHead p (key l s) ++ tail ∧
        body.before mid = body.before s ∧
        (body.permissions mid t → body.permissions s t) ∧
        (body.abi sub mid t → abi l s t)) :
    Equal (requirements (withPrefix body image entry key run abi)) := by
  let m := withPrefix body image entry key run abi
  have result (l : Load p) (s t : body.State) (events : List Access)
      (h : entry l s) (r : run l s events t) :
      ∃ sub mid, body.entry sub mid ∧ body.key sub mid = suffixKey p (key l s) ∧
        body.run sub mid (body.trace (body.key sub mid)) t ∧
        events = m.trace (m.key l s) ∧ body.before mid = body.before s ∧
        (body.permissions mid t → body.permissions s t) ∧
        (body.abi sub mid t → abi l s t) := by
    obtain ⟨sub, mid, tail, loaded, same, steps, exactEvents, mem, perms, returned⟩ :=
      decompose l s events t h r
    obtain ⟨chosen, chosenRun⟩ := old.terminationAndBounds.1 sub mid loaded
    have exactTail := old.publicControlAndAddresses sub mid t sub mid chosen _ _ loaded loaded
      rfl steps chosenRun
    rw [exactTail] at steps exactEvents
    refine ⟨sub, mid, loaded, same, steps, ?_, mem, perms, returned⟩
    simpa [m, withPrefix, same] using exactEvents
  apply completed m
  · intro l s t h r
    obtain ⟨sub, mid, loaded, same, steps, _, _, _, _⟩ := result l s t _ h r
    have out := old.referenceStatus sub mid t loaded steps
    change body.status t = (results (body.key sub mid)).1 at out
    rw [same] at out
    exact out
  · intro l s t h r
    obtain ⟨sub, mid, loaded, same, steps, _, mem, perms, _⟩ := result l s t _ h r
    have out := old.referenceOutput sub mid t loaded steps
    change (match (results (body.key sub mid)).2 with
        | some (tag, start, stop) => body.word t (body.key sub mid).output = tag ∧
            body.word t (address (body.key sub mid).output 8) = start ∧
            body.word t (address (body.key sub mid).output 16) = stop
        | none => body.before t = body.before mid) ∧ _ at out
    rw [same] at out
    exact ⟨mem ▸ out.1, mem ▸ out.2.1, perms out.2.2⟩
  · intro l s h e member
    obtain ⟨base, offset, accessible, g⟩ := geometry l s h
    change e ∈ alignedHead p (key l s) ++ body.trace (suffixKey p (key l s)) at member
    rcases List.mem_append.mp member with head | tail
    · exact headSafe g e head
    · obtain ⟨sub, mid, loaded, same, _⟩ := compose l s h
      apply bodySafe g
      have got := old.memoryBounds sub mid loaded e (same ▸ tail)
      simpa only [safe, same] using got
  · intro l s t h r
    obtain ⟨sub, mid, loaded, _, steps, _, _, _, returned⟩ := result l s t _ h r
    exact returned (old.callingConvention.2 sub mid t loaded steps)
  · constructor
    · intro l s h
      obtain ⟨sub, mid, loaded, same, extend⟩ := compose l s h
      obtain ⟨t, steps⟩ := old.terminationAndBounds.1 sub mid loaded
      exact ⟨t, by simpa [m, withPrefix, same] using extend _ t steps⟩
    · intro l s h
      obtain ⟨sub, mid, loaded, same, _⟩ := compose l s h
      have lim := old.terminationAndBounds.2 sub mid loaded
      change (body.trace (body.key sub mid)).length ≤ body.bound (body.key sub mid).bytes.length at lim
      rw [same] at lim
      change (alignedHead p (key l s) ++ body.trace (suffixKey p (key l s))).length ≤
        (prefixSites p).length + body.bound (key l s).bytes.length
      simpa only [alignedHead, List.length_append, List.length_map] using
        Nat.add_le_add_left lim (prefixSites p).length
  · intro l s t events h r
    exact (result l s t events h r).choose_spec.choose_spec.2.2.2.1
  · intro l s h
    obtain ⟨sub, mid, loaded, same, _⟩ := compose l s h
    have internal := old.interactionReference sub mid loaded
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    change e ∈ alignedHead p (key l s) ++ body.trace (suffixKey p (key l s)) at member
    apply if_pos
    change e.pc ∈ (prefixSites p).map (address (key l s).entry) ++
      body.ordinary (address (key l s).entry (prefixSize p))
    apply List.mem_append.mpr
    rcases List.mem_append.mp member with head | tail
    · left
      rw [alignedHead, List.mem_map] at head
      obtain ⟨i, hi, rfl⟩ := head
      split <;> exact List.mem_map.mpr ⟨i, hi, rfl⟩
    · right
      change ((body.trace (body.key sub mid)).filterMap _) = [] at internal
      have ordinary := List.filterMap_eq_nil_iff.mp internal e (same ▸ tail)
      rw [same] at ordinary
      split at ordinary
      next yes => exact yes
      next => contradiction

end Quic.DerTake
