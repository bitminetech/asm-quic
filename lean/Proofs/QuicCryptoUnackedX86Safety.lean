import Proofs.QuicCryptoUnackedX86Replay

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem fetchFits (k : Public) (code : (Region.mk k.entry x86Image.length).Valid)
    {i n : Nat} (width : 0 < n) (inside : offsets[i]! + n ≤ 158) :
    fits ⟨k.entry, x86Image.length⟩ (site k.entry i) n :=
  address_fits _ code _ _ width inside

theorem idleAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {i n : Nat} (width : 0 < n) (inside : offsets[i]! + n ≤ 158) :
    Allowed os.profile x86Image.length k (idle k.entry i n) := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩ <;> simp [idle]

theorem readAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {i n size : Nat} {a : Address} (width : 0 < n) (inside : offsets[i]! + n ≤ 158)
    (space : fits k.layout.stateRegion a size ∨ fits k.layout.requestRegion a size ∨
      fits (stackRegion os.profile k) a size) :
    Allowed os.profile x86Image.length k (readAt k.entry i n a size) := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact space
  · simp [readAt]

theorem writeAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {i n : Nat} {a : Address} (width : 0 < n) (inside : offsets[i]! + n ≤ 158)
    (space : fits k.layout.resultRegion a 8 ∨ fits (stackRegion os.profile k) a 8) :
    Allowed os.profile x86Image.length k (writeAt k.entry i n a) := by
  refine ⟨width, fetchFits k code width inside, ?_, ?_⟩
  · simp [writeAt]
  · intro x y equality
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equality)
    exact space

theorem stackFits {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {k : Nat} (off : k ≤ 8) :
    fits (stackRegion os.profile (key (os := os) l s))
      (address (s.machine.regs.rsp - 8) k) 8 := by
  rw [stackFull]
  exact address_fits _ (stackExtent h) k 8 (by decide) (by change k + 8 ≤ 16; omega)

theorem entryAllowed {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {e : Access} (inside : e ∈ entryTrace (key (os := os) l s)) :
    Allowed os.profile x86Image.length (key (os := os) l s) e := by
  simp only [entryTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact writeAllowed h.geometry.1 (by decide) (by decide) (Or.inr (by simpa only [address_zero] using stackFits h (k := 0) (by decide)))
  · apply readAllowed h.geometry.1 (by decide) (by decide)
    exact Or.inr (.inl (by simpa using fit_request h.wellFormed (off := 0) (width := 8) (by decide) (by decide)))
  · exact idleAllowed h.geometry.1 (by decide) (by decide)
  · exact readAllowed h.geometry.1 (by decide) (by decide)
      (Or.inr (.inl (fit_request h.wellFormed (by decide) (by decide))))
  · exact idleAllowed h.geometry.1 (by decide) (by decide)
  · exact readAllowed h.geometry.1 (by decide) (by decide) (Or.inl (fit_sent h.wellFormed))
  · exact readAllowed h.geometry.1 (by decide) (by decide) (Or.inl (fit_conn h.wellFormed (by decide) (by decide)))
  · exact idleAllowed h.geometry.1 (by decide) (by decide)
  · exact idleAllowed h.geometry.1 (by decide) (by decide)

theorem finishAllowed {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {e : Access} (inside : e ∈ finishTrace (key (os := os) l s)) :
    Allowed os.profile x86Image.length (key (os := os) l s) e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · exact writeAllowed h.geometry.1 (by decide) (by decide) (Or.inl (fit_result h.wellFormed))
  · exact idleAllowed h.geometry.1 (by decide) (by decide)
  · exact readAllowed h.geometry.1 (by decide) (by decide) (Or.inr (.inr (by simpa only [address_zero] using stackFits h (k := 0) (by decide))))
  · have atRsp : address (s.machine.regs.rsp - 8) 8 = s.machine.regs.rsp := by
      unfold address
      change s.machine.regs.rsp - 8#64 + 8#64 = s.machine.regs.rsp
      bv_omega
    apply readAllowed h.geometry.1 (by decide) (by decide)
    exact Or.inr (.inr (by simpa only [atRsp] using stackFits h (k := 8) (by decide)))

theorem ringStartAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) {e : Access}
    (inside : e ∈ ringTrace k.entry k.layout) : Allowed os.profile x86Image.length k e := by
  simp only [ringTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact idleAllowed code (by decide) (by decide) |
      exact readAllowed code (by decide) (by decide) (Or.inl (fit_conn well (by decide) (by decide)))

theorem advanceAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {e : Access} (inside : e ∈ recordAdvanceTrace k.entry) : Allowed os.profile x86Image.length k e := by
  simp only [recordAdvanceTrace, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;> exact idleAllowed code (by decide) (by decide)

theorem eachFrameAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j i : Nat} (row : j < k.layout.count) (ref : i < 6) (crypto : Bool) {e : Access}
    (inside : e ∈ frameTrace k.entry k.layout j i crypto) : Allowed os.profile x86Image.length k e := by
  have kind : Allowed os.profile x86Image.length k
       (readAt k.entry 25 3 (framePtr k.layout j i) 1) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by unfold frameOffset recordSize; omega)))
  have word : Allowed os.profile x86Image.length k
      (readAt k.entry 27 4 (address (k.layout.slot j) (packedOffset i))) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by unfold packedOffset recordSize; omega)))
  cases crypto <;>
    simp only [frameTrace, frameHeadTrace, frameTailTrace, offsetTrace, Bool.false_eq_true, if_false, if_true, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at inside
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact kind | exact idleAllowed code (by decide) (by decide)
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact kind | exact word | exact idleAllowed code (by decide) (by decide)

theorem framesAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j : Nat} (row : j < k.layout.count) (refs : List Bool) {i : Nat}
    (count : i + refs.length ≤ 6) {e : Access}
    (inside : e ∈ framesTrace k.entry k.layout j i refs) : Allowed os.profile x86Image.length k e := by
  induction refs generalizing i with
  | nil =>
    simp [framesTrace, frameHeadTrace] at inside
    rcases inside with rfl | rfl <;> exact idleAllowed code (by decide) (by decide)
  | cons crypto rest ih =>
    simp only [framesTrace, List.mem_append] at inside
    have le : i + (crypto::rest).length ≤ 6 := count
    rw [List.length_cons] at le
    exact inside.elim (eachFrameAllowed code well row (by omega) crypto) (ih (by omega))

theorem recordAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots)
    {j : Nat} (row : j < k.layout.count) {e : Access}
    (inside : e ∈ recordTrace k.entry k.layout j
      (recordShape k.layout.space (k.layout.record slots j))) : Allowed os.profile x86Image.length k e := by
  let packet := k.layout.record slots j
  have flags : Allowed os.profile x86Image.length k
      (readAt k.entry 17 4 (address (k.layout.slot j) flagsOffset) 1) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have pn : Allowed os.profile x86Image.length k
      (readAt k.entry 19 4 (address (k.layout.slot j) spaceOffset) 1) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  have count : Allowed os.profile x86Image.length k
      (readAt k.entry 21 4 (address (k.layout.slot j) frameCountOffset) 1) :=
    readAllowed code (by decide) (by decide) (Or.inl (fit_slot well row (by decide) (by decide)))
  change e ∈ recordTrace k.entry k.layout j (recordShape k.layout.space packet) at inside
  cases live : packet.live
  · simp [recordTrace, recordShape, live, liveTrace] at inside
    rcases inside with rfl | rfl
    · exact flags
    · exact idleAllowed code (by decide) (by decide)
  · by_cases space : packet.space = k.layout.space
    · simp [recordTrace, recordShape, live, space, liveTrace, spaceTrace, selectedTrace] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | frames
      · exact flags
      · exact idleAllowed code (by decide) (by decide)
      · exact pn
      · exact idleAllowed code (by decide) (by decide)
      · exact count
      · exact idleAllowed code (by decide) (by decide)
      · exact framesAllowed code well row _ (by simpa using well.frameLimit j row live space) frames
    · simp [recordTrace, recordShape, live, space, liveTrace, spaceTrace, selectedTrace] at inside
      rcases inside with rfl | rfl | rfl | rfl <;>
        first | exact flags | exact pn | exact idleAllowed code (by decide) (by decide)

theorem recordsAllowed {os : OS} {k : Public} (code : (Region.mk k.entry x86Image.length).Valid)
    {slots : Nat → Record} (well : WellFormed k.layout slots) (rest : List Record) {j : Nat}
    (layout : (occupied k.layout.head k.layout.count k.layout.capacity slots).drop j = rest)
    {e : Access} (inside : e ∈ recordsTrace k.entry k.layout j (rest.map (recordShape k.layout.space))) :
    Allowed os.profile x86Image.length k e := by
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
    Allowed os.profile x86Image.length (key (os := os) l s) e := by
  simp only [entireTrace, List.mem_append] at inside
  rcases inside with (init | scan) | finish
  · exact entryAllowed h init
  · unfold bodyTrace at scan
    split at scan
    · exact False.elim (List.not_mem_nil scan)
    · rcases List.mem_append.mp scan with start | records
      · exact ringStartAllowed h.geometry.1 h.wellFormed start
      · exact recordsAllowed h.geometry.1 h.wellFormed _ List.drop_zero records
  · exact finishAllowed h finish

end Quic.CryptoUnacked.X86_64
