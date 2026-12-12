import Proofs.QuicCryptoUnackedRISCV64Replay

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000



theorem fetchFits (k : Public) (code : (Region.mk k.entry rvImage.length).Valid)
    {i n : Nat} (width : 0 < fetchWidth i n) (inside : i + fetchWidth i n ≤ 150) :
    fits ⟨k.entry, rvImage.length⟩ (address k.entry i) (fetchWidth i n) :=
  address_fits _ code _ _ width inside

theorem plainAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {i n : Nat} (width : 0 < fetchWidth i n) (inside : i + fetchWidth i n ≤ 150) :
    Allowed .linuxRV rvImage.length k (plain k.entry i n) := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩ <;> simp [plain]

theorem readAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {i n size : Nat} {a : Baseline.Address} (width : 0 < fetchWidth i n) (inside : i + fetchWidth i n ≤ 150)
    (space : fits k.layout.stateRegion a size ∨ fits k.layout.requestRegion a size) :
    Allowed .linuxRV rvImage.length k ⟨address k.entry i, fetchWidth i n, some (a, size), none⟩ := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact space.imp id Or.inl
  · simp

theorem writeAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {i n : Nat} {a : Baseline.Address} (width : 0 < fetchWidth i n) (inside : i + fetchWidth i n ≤ 150)
    (space : fits k.layout.resultRegion a 8) :
    Allowed .linuxRV rvImage.length k (writeAt k.entry i n a) := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩
  · simp [writeAt]
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact Or.inl space

theorem prefixAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {e : Access} (inside : e ∈ prefixTrace l.actualEntry s.layout) :
    Allowed .linuxRV rvImage.length (key l s) e := by
  simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact plainAllowed h.geometry.1 (by decide) (by decide)
          | exact readAllowed h.geometry.1 (by decide) (by decide) (.inl (fit_sent h.wellFormed))
          | exact readAllowed h.geometry.1 (by decide) (by decide)
              (.inl (fit_conn h.wellFormed (by decide) (by decide)))
          | exact readAllowed h.geometry.1 (by decide) (by decide)
              (.inr (fit_request h.wellFormed (by decide) (by decide)))
          | exact readAllowed h.geometry.1 (by decide) (by decide)
              (.inr (by
                simpa only [address_zero] using
                  (fit_request h.wellFormed (off := 0) (width := 8) (by decide) (by decide))))

theorem ringAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {e : Access}
    (inside : e ∈ ringTrace k.entry k.layout) : Allowed .linuxRV rvImage.length k e := by
  simp only [ringTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact plainAllowed code (by decide) (by decide)
          | exact readAllowed code (by decide) (by decide)
              (.inl (fit_conn well (by decide) (by decide)))

theorem finishAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {e : Access} (inside : e ∈ finishTrace (key l s)) :
    Allowed .linuxRV rvImage.length (key l s) e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl <;>
    first | exact plainAllowed h.geometry.1 (by decide) (by decide)
          | exact writeAllowed h.geometry.1 (by decide) (by decide) (fit_result h.wellFormed)

theorem advanceAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {j : Nat} {e : Access} (inside : e ∈ advanceTrace k.entry k.layout j) :
    Allowed .linuxRV rvImage.length k e := by
  by_cases wrap : address (k.layout.slot j) recordSize = ringEnd k.layout
  · simp [advanceTrace, wrap] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl <;> exact plainAllowed code (by decide) (by decide)
  · simp [advanceTrace, wrap] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> exact plainAllowed code (by decide) (by decide)

theorem framesAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {j : Nat} (row : j < k.layout.count)
    (refs : List Bool) {i : Nat} (count : i + refs.length ≤ 6) {e : Access}
    (inside : e ∈ framesTrace k.entry k.layout j i refs) : Allowed .linuxRV rvImage.length k e := by
  induction refs generalizing i with
  | nil =>
    simp only [framesTrace, frameCheck, List.mem_singleton] at inside
    subst e
    exact plainAllowed code (by decide) (by decide)
  | cons crypto rest ih =>
    have count' : i + rest.length + 1 ≤ 6 := by simpa [Nat.add_assoc] using count
    have kind : Allowed .linuxRV rvImage.length k (readByteAt k.entry 90 4 (framePtr k.layout j i)) :=
      readAllowed code (by decide) (by decide)
        (.inl (fit_slot well row (off := frameOffset i) (width := 1) (by decide) (by
          unfold frameOffset recordSize
          omega)))
    have packed : Allowed .linuxRV rvImage.length k (readAt k.entry 100 2 (packedPtr k.layout j i)) :=
      readAllowed code (by decide) (by decide)
        (.inl (fit_slot well row (off := packedOffset i) (width := 8) (by decide) (by
          unfold packedOffset recordSize
          omega)))
    cases crypto <;>
      simp [framesTrace, frameCheck, kindTrace, offsetTrace, frameTail] at inside
    · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail <;>
        first | exact kind | exact plainAllowed code (by decide) (by decide) | exact ih (by omega) tail
    · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail <;>
        first | exact kind | exact packed | exact plainAllowed code (by decide) (by decide) | exact ih (by omega) tail

theorem recordAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j : Nat} (row : j < k.layout.count) {e : Access}
    (inside : e ∈ recordTrace k.entry k.layout j
      (recordShape k.layout.space (k.layout.record slots j))) : Allowed .linuxRV rvImage.length k e := by
  let packet := k.layout.record slots j
  have flags : Allowed .linuxRV rvImage.length k
      (readByteAt k.entry 58 4 (address (k.layout.slot j) flagsOffset)) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have pn : Allowed .linuxRV rvImage.length k
      (readByteAt k.entry 70 4 (address (k.layout.slot j) spaceOffset)) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have count : Allowed .linuxRV rvImage.length k
      (readByteAt k.entry 78 4 (address (k.layout.slot j) frameCountOffset)) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  change e ∈ recordTrace k.entry k.layout j (recordShape k.layout.space packet) at inside
  cases live : packet.live
  · simp [recordTrace, recordShape, live, liveTrace] at inside
    rcases inside with rfl | rfl | rfl <;>
      first | exact flags | exact plainAllowed code (by decide) (by decide)
  · by_cases space : packet.space = k.layout.space
    · simp [recordTrace, recordShape, live, space, liveTrace, spaceTrace, countTrace] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | frames
      · exact flags
      · exact plainAllowed code (by decide) (by decide)
      · exact plainAllowed code (by decide) (by decide)
      · exact pn
      · exact plainAllowed code (by decide) (by decide)
      · exact count
      · exact plainAllowed code (by decide) (by decide)
      · exact framesAllowed code well row _ (by simpa using well.frameLimit j row live space) frames
    · simp [recordTrace, recordShape, live, space, liveTrace, spaceTrace, countTrace] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl <;>
        first | exact flags | exact pn | exact plainAllowed code (by decide) (by decide)

theorem recordsAllowed {k : Public} (code : (Region.mk k.entry rvImage.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) (rest : List Record) {j : Nat}
    (layout : (occupied k.layout.head k.layout.count k.layout.capacity slots).drop j = rest)
    {e : Access} (inside : e ∈ recordsTrace k.entry k.layout j (rest.map (recordShape k.layout.space))) :
    Allowed .linuxRV rvImage.length k e := by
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

theorem allowedTrace {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {e : Access} (inside : e ∈ entireTrace (key l s)) :
    Allowed .linuxRV rvImage.length (key l s) e := by
  simp only [entireTrace, List.mem_append] at inside
  rcases inside with (init | scan) | finish
  · exact prefixAllowed h init
  · unfold bodyTrace at scan
    split at scan
    · exact False.elim (List.not_mem_nil scan)
    · rcases List.mem_append.mp scan with start | records
      · exact ringAllowed h.geometry.1 h.wellFormed start
      · exact recordsAllowed h.geometry.1 h.wellFormed _ List.drop_zero records
  · exact finishAllowed h finish

end Quic.CryptoUnacked.RISCV64
