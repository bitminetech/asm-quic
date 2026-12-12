import Proofs.QuicCryptoUnackedARM64Result

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem fetchFits (k : Public) (code : (Region.mk k.entry armImage.length).Valid)
    {i : Nat} (inside : i < 39) : fits ⟨k.entry, armImage.length⟩ (site k.entry i) 4 :=
  address_fits _ code _ _ (by decide) (by change 4*i+4 ≤ 156; omega)

theorem idleAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {i : Nat} (inside : i < 39) : Allowed os.profile armImage.length k (idle k.entry i) := by
  refine ⟨by change 0 < 4; decide, fetchFits k code inside, ?_, ?_⟩ <;> simp [idle]

theorem readAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {i n : Nat} {a : Address} (inside : i < 39)
    (space : fits k.layout.stateRegion a n ∨ fits k.layout.requestRegion a n) :
    Allowed os.profile armImage.length k (readWidth k.entry i a n) := by
  refine ⟨by change 0 < 4; decide, fetchFits k code inside, ?_, ?_⟩
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact space.elim Or.inl (Or.inr ∘ Or.inl)
  · simp [readWidth]

theorem writeAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {i : Nat} (inside : i < 39) (space : fits k.layout.resultRegion k.layout.result 8) :
    Allowed os.profile armImage.length k (writeAt k.entry i k.layout.result) := by
  refine ⟨by change 0 < 4; decide, fetchFits k code inside, ?_, ?_⟩
  · simp [writeAt]
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact Or.inl space

theorem setupAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {e : Access}
    (inside : e ∈ setupTrace k.entry k.layout) : Allowed os.profile armImage.length k e := by
  simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply readAllowed code (by decide)
    exact Or.inr (by simpa using fit_request well (off := 0) (width := 16) (by decide) (by decide))
  · exact idleAllowed code (by decide)
  · exact idleAllowed code (by decide)
  · exact idleAllowed code (by decide)
  · exact readAllowed code (by decide) (Or.inl (fit_sent well))
  · exact readAllowed code (by decide) (Or.inl (fit_conn well (by decide) (by decide)))
  · exact idleAllowed code (by decide)

theorem ringStartAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {e : Access}
    (inside : e ∈ ringStartTrace k.entry k.layout) : Allowed os.profile armImage.length k e := by
  simp only [ringStartTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readAllowed code (by decide) (Or.inl (fit_conn well (by decide) (by decide)))
  · exact idleAllowed code (by decide)
  · exact readAllowed code (by decide) (Or.inl (fit_conn well (by decide) (by decide)))
  · exact idleAllowed code (by decide)
  · exact readAllowed code (by decide) (Or.inl (fit_conn well (by decide) (by decide)))
  · exact idleAllowed code (by decide)

theorem finishAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {e : Access}
    (inside : e ∈ finishTrace k.entry k.layout) : Allowed os.profile armImage.length k e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact writeAllowed code (by decide) (fit_result well)
  · exact idleAllowed code (by decide)
  · exact idleAllowed code (by decide)

theorem advanceAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {e : Access} (inside : e ∈ recordAdvanceTrace k.entry) : Allowed os.profile armImage.length k e := by
  simp only [recordAdvanceTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;> exact idleAllowed code (by decide)

theorem eachFrameAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j i : Nat} (row : j < k.layout.count) (ref : i < 6) (crypto : Bool) {e : Access}
    (inside : e ∈ frameTrace k.entry k.layout j i crypto) : Allowed os.profile armImage.length k e := by
  have kind : Allowed os.profile armImage.length k
       (readWidth k.entry 21 (framePtr k.layout j i) 1) :=
    readAllowed code (by decide) (Or.inl (fit_slot well row (by decide) (by unfold frameOffset recordSize; omega)))
  have word : Allowed os.profile armImage.length k
      (readAt k.entry 24 (address (k.layout.slot j) (packedOffset i))) :=
    readAllowed code (by decide) (Or.inl (fit_slot well row (by decide) (by unfold packedOffset recordSize; omega)))
  cases crypto <;>
    simp only [frameTrace, Bool.false_eq_true, if_false, if_true, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at inside
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact kind | exact idleAllowed code (by decide)
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact kind | exact word | exact idleAllowed code (by decide)

theorem framesAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j : Nat} (row : j < k.layout.count) (refs : List Bool) {i : Nat}
    (count : i + refs.length ≤ 6) {e : Access}
    (inside : e ∈ framesTrace k.entry k.layout j i refs) : Allowed os.profile armImage.length k e := by
  induction refs generalizing i with
  | nil =>
    have eq : e = idle k.entry 20 := by simpa [framesTrace] using inside
    subst e
    exact idleAllowed code (by decide)
  | cons crypto rest ih =>
    simp only [framesTrace, List.mem_append] at inside
    have le : i + (crypto::rest).length ≤ 6 := count
    rw [List.length_cons] at le
    exact inside.elim (eachFrameAllowed code well row (by omega) crypto) (ih (by omega))

theorem recordAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j : Nat} (row : j < k.layout.count) {e : Access}
    (inside : e ∈ recordTrace k.entry k.layout j
      (recordShape k.layout.space (k.layout.record slots j))) : Allowed os.profile armImage.length k e := by
  let packet := k.layout.record slots j
  have flags : Allowed os.profile armImage.length k
      (readWidth k.entry 13 (address (k.layout.slot j) flagsOffset) 1) :=
    readAllowed code (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have pn : Allowed os.profile armImage.length k
      (readWidth k.entry 15 (address (k.layout.slot j) spaceOffset) 1) :=
    readAllowed code (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have count : Allowed os.profile armImage.length k
      (readWidth k.entry 18 (address (k.layout.slot j) frameCountOffset) 1) :=
    readAllowed code (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  change e ∈ recordTrace k.entry k.layout j (recordShape k.layout.space packet) at inside
  cases live : packet.live
  · simp [recordTrace, recordShape, live] at inside
    rcases inside with rfl | rfl
    · exact flags
    · exact idleAllowed code (by decide)
  · by_cases space : packet.space = k.layout.space
    · simp [recordTrace, recordShape, live, space] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | frames
      · exact flags
      · exact idleAllowed code (by decide)
      · exact pn
      · exact idleAllowed code (by decide)
      · exact idleAllowed code (by decide)
      · exact count
      · exact idleAllowed code (by decide)
      · exact framesAllowed code well row _ (by simpa using well.frameLimit j row live space) frames
    · simp [recordTrace, recordShape, live, space] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl <;>
        first | exact flags | exact pn | exact idleAllowed code (by decide)

theorem recordsAllowed {os : OS} {k : Public} (code : (Region.mk k.entry armImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) (rest : List Record) {j : Nat}
    (layout : (occupied k.layout.head k.layout.count k.layout.capacity slots).drop j = rest)
    {e : Access} (inside : e ∈ recordsTrace k.entry k.layout j (rest.map (recordShape k.layout.space))) :
    Allowed os.profile armImage.length k e := by
  induction rest generalizing j with
  | nil => simp [recordsTrace] at inside
  | cons packet rest ih =>
    have len := congrArg List.length layout
    rw [List.length_drop, occupied_length, List.length_cons] at len
    have row : j < k.layout.count := by omega
    have hn : j < (occupied k.layout.head k.layout.count k.layout.capacity slots).length := by
      rwa [occupied_length]
    rw [List.drop_eq_getElem_cons hn, occupied_get] at layout
    obtain ⟨rfl, remaining⟩ := List.cons.inj layout
    simp only [List.map_cons, recordsTrace, List.mem_append] at inside
    rcases inside with (record | advance) | tail
    · exact recordAllowed code well row record
    · exact advanceAllowed code advance
    · exact ih remaining tail

theorem allowedTrace {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {e : Access} (inside : e ∈ entireTrace (key (os := os) l s)) :
    Allowed os.profile armImage.length (key (os := os) l s) e := by
  simp only [entireTrace, List.mem_append] at inside
  rcases inside with (init | scan) | finish
  · exact setupAllowed h.geometry.1 h.wellFormed init
  · split at scan
    · exact False.elim (List.not_mem_nil scan)
    · rcases List.mem_append.mp scan with start | records
      · exact ringStartAllowed h.geometry.1 h.wellFormed start
      · exact recordsAllowed h.geometry.1 h.wellFormed _ List.drop_zero records
  · exact finishAllowed h.geometry.1 h.wellFormed finish

end Quic.CryptoUnacked.ARM64
