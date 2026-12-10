import Expected.QuicNonceContract
import Proofs.QuicPut24Contract

namespace Quic.Nonce.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem fetch_site_fits (p : Profile) :
    ∀ s ∈ fetchSites p, s.1 + s.2 ≤ imageSize p ∧ 0 < s.2 := by
  have check (p : Profile) : (fetchSites p).all
      (fun s => decide (s.1 + s.2 ≤ imageSize p ∧ 0 < s.2)) = true := by
    cases p <;> decide +kernel
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp (check p) s hs)

private def coreAccesses (k : Key) : List Event :=
  [⟨.read,k.keys+16,8⟩, ⟨.read,k.keys+24,4⟩, ⟨.read,k.number,8⟩,
   ⟨.write,k.output,8⟩, ⟨.write,k.output+8,4⟩, ⟨.write,k.output+12,4⟩]

private def loopAccesses (k : Key) : List Event :=
  (List.range 8).flatMap fun i =>
    let a := k.output + BitVec.ofNat 64 (4+i)
    [⟨.read,a,1⟩, ⟨.write,a,1⟩]

private theorem access_shape (p : Profile) (k : Key) :
    accessEvents (trace p k) = coreAccesses k ++
      (if p = .linuxRV then loopAccesses k
       else if p.stack = 8 then [⟨.read,k.stack,8⟩] else []) := by
  cases p <;> rfl

theorem footprint_from_extents (p : Profile) (k : Key)
    (text : (Region.mk k.entry (imageSize p)).Valid)
    (keys : (Region.mk k.keys 48).Valid)
    (number : (Region.mk k.number 8).Valid)
    (output : (Region.mk k.output 16).Valid)
    (stack : p.stack = 8 → (Region.mk k.stack 8).Valid) : Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨off,width⟩, mem, rfl⟩ := List.mem_map.mp he
    have bound := fetch_site_fits p (off,width) mem
    exact offset_fits k.entry _ off width text bound.1 bound.2
  · intro e he
    rw [access_shape, List.mem_append] at he
    rcases he with core | special
    · simp only [coreAccesses, List.mem_cons, List.not_mem_nil, or_false] at core
      rcases core with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (offset_fits _ _ 16 8 keys (by decide) (by decide))
      · exact Or.inl (offset_fits _ _ 24 4 keys (by decide) (by decide))
      · exact Or.inr (Or.inl (by simpa using offset_fits _ _ 0 8 (kind := .read) number (by decide) (by decide)))
      · simpa using offset_fits _ _ 0 8 (kind := .write) output (by decide) (by decide)
      · exact offset_fits _ _ 8 4 output (by decide) (by decide)
      · exact offset_fits _ _ 12 4 output (by decide) (by decide)
    · split at special
      next rv =>
        obtain ⟨i, hi, event⟩ := List.mem_flatMap.mp special
        have hi := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at event
        rcases event with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨rv, offset_fits _ _ _ 1 output (by omega) (by decide)⟩))
        · exact offset_fits _ _ _ 1 output (by omega) (by decide)
      next =>
        split at special
        next width =>
          obtain rfl := List.mem_singleton.mp special
          exact Or.inr (Or.inr (Or.inl (by
            simpa [width] using (offset_fits _ _ 0 8 (kind := .read) (stack width) (by decide) (by decide)))))
        next => simp at special

private theorem access_kind (events : List TraceEvent) (e : Event)
    (member : e ∈ accessEvents events) : e.kind = .read ∨ e.kind = .write := by
  obtain ⟨⟨_, rd, wr⟩, _, access⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp access with read | write
  · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp read
    exact Or.inl rfl
  · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp write
    exact Or.inr rfl

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s t ∧ m.Output s t ∧ m.frame s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s a b, m.fetched load s a → m.fetched load s b → a = b)
    (observed : ∀ load s, m.admitted load s → m.observed load s)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.key load s)) :
    Equal m.Requirements := by
  have run : m.All (fun load s t => m.Output s t ∧ m.frame s t ∧ m.returned load s t ∧ m.status t = some 0) := by
    intro load s t entry actual
    obtain ⟨done, fetched, spec⟩ := replay load s entry
    cases unique load s t done actual fetched
    exact spec
  have disclose : m.All (fun _ s t => m.status t = some 0 ∧ m.Output s t ∧ m.frame s t) := by
    intro load s t entry actual
    obtain ⟨out, frame, _, status⟩ := run load s t entry actual
    exact ⟨status, out, frame⟩
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s t h f => (disclose load s t h f).1
  · intro load s t h f
    rw [(disclose load s t h f).1]
    decide
  · exact fun load s t h f => (disclose load s t h f).2
  · intro load other s t a b hs ht fa fb iv pn i
    rw [(run load s a hs fa).1 i, (run other t b ht fb).1 i, iv, pn]
  · exact fun load s t h f _ => (disclose load s t h f).2.2
  · exact disclose
  · exact fun load s _ h _ => bounded load s h
  · exact fun load s t h f => (run load s t h f).2.2.1
  · constructor
    · intro load s h
      obtain ⟨t, step, _⟩ := replay load s h
      exact ⟨t, step⟩
    · intro key
      cases p <;> rfl
  · exact ⟨observed, fun _ _ _ _ same => congrArg _ same⟩
  · exact disclose
  · exact fun _ _ _ _ _ _ same => congrArg _ same
  · exact fun _ _ _ _ _ _ h => access_kind _ _ h

end Quic.Nonce.Registered
