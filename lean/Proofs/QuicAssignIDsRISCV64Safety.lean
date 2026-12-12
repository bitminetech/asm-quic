import Proofs.QuicAssignIDsRISCV64Output

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem fetchFits {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat}
    (positive : 0 < fetchWidth i n) (hi : i + fetchWidth i n ≤ 90) :
    Fits (codeRegion .linuxRV (key l s)) (address l.actualEntry i) (fetchWidth i n) := by
  have bound : l.actualEntry.toNat + 90 ≤ 2^64 := h.geometry.validCode
  change l.actualEntry.toNat ≤ (address l.actualEntry i).toNat ∧
    (address l.actualEntry i).toNat + fetchWidth i n ≤ l.actualEntry.toNat + 90
  rw [addressNat (by omega : l.actualEntry.toNat + i < 2^64)]
  omega

theorem plainAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat}
    (positive : 0 < fetchWidth i n) (hi : i + fetchWidth i n ≤ 90) :
    Allowed .linuxRV (key l s) (plain l.actualEntry i n) := by
  refine ⟨positive, fetchFits h positive hi, ?_, ?_⟩
  all_goals intro _ _ he; contradiction

theorem readAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat}
    (positive : 0 < fetchWidth i n) (hi : i + fetchWidth i n ≤ 90) {a : Baseline.Address}
    (admitted : a ∈ readAddresses (key l s)) :
    Allowed .linuxRV (key l s) (readAt l.actualEntry i n a) := by
  refine ⟨positive, fetchFits h positive hi, ?_, ?_⟩
  · intro addr n eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact .inl ⟨admitted, rfl, readFits l s.stack h.wellFormed admitted⟩
  · intro _ _ he
    contradiction

theorem writeAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {i n : Nat}
    (positive : 0 < fetchWidth i n) (hi : i + fetchWidth i n ≤ 90) {a : Baseline.Address}
    (admitted : a ∈ writeAddresses (key l s)) :
    Allowed .linuxRV (key l s) (writeAt l.actualEntry i n a) := by
  refine ⟨positive, fetchFits h positive hi, ?_, ?_⟩
  · intro _ _ he
    contradiction
  · intro addr n eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨admitted, rfl, writeFits l s.stack h.wellFormed admitted⟩

theorem setupAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    (e : Access) (member : e ∈ setupTrace l.actualEntry s.layout) :
    Allowed .linuxRV (key l s) e := by
  simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact plainAllowed h (by decide) (by decide) |
      exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))

theorem rowAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {links : List Flag} (domain : Domains (key l s) links)
    {row : Flag} (hr : row ∈ links) {event : Access}
    (he : event ∈ rowTrace l.actualEntry s.layout row) :
    Allowed .linuxRV (key l s) event := by
  cases bit : row.2 <;>
    simp only [rowTrace, bit, Bool.false_eq_true, if_false, if_true, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact plainAllowed h (by decide) (by decide) |
        exact readAllowed h (by decide) (by decide) (domain.id row hr) |
        exact readAllowed h (by decide) (by decide) (domain.next row hr)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact plainAllowed h (by decide) (by decide) |
        exact readAllowed h (by decide) (by decide) (domain.id row hr) |
        exact readAllowed h (by decide) (by decide) (domain.next row hr)

theorem loopAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s) (credit : Nat) (links : List Flag)
    (domain : Domains (key l s) links) {event : Access}
    (member : event ∈ loopTrace l.actualEntry s.layout credit links) :
    Allowed .linuxRV (key l s) event := by
  have classify (links : List Flag) (domain : Domains (key l s) links) (event : Access)
      (he : event ∈ [plain l.actualEntry 28 4] ++ locateTrace l.actualEntry s.layout ++
        scanTrace l.actualEntry s.layout links ++ [plain l.actualEntry 64 2]) :
      Allowed .linuxRV (key l s) event := by
    simp only [locateTrace, scanTrace, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | scan
    · exact plainAllowed h (by decide) (by decide)
    · exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))
    · exact plainAllowed h (by decide) (by decide)
    · rcases scan with (rows | rfl) | rfl
      · obtain ⟨row, hr, he⟩ := List.mem_flatMap.mp rows
        exact rowAllowed h domain hr he
      all_goals exact plainAllowed h (by decide) (by decide)
  induction credit generalizing links with
  | zero =>
    simp only [loopTrace, exitTrace, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact plainAllowed h (by decide) (by decide)
  | succ n ih =>
    unfold loopTrace at member
    cases order : oldestFirst links with
    | nil =>
      rw [order] at member
      rcases List.mem_append.mp member with body | exit
      · exact classify links domain event body
      · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
        rcases exit with rfl | rfl <;> exact plainAllowed h (by decide) (by decide)
    | cons slot rest =>
      rw [order] at member
      rcases List.mem_append.mp member with front | tail
      · rcases List.mem_append.mp front with body | writes
        · exact classify links domain event body
        · simp only [commitTrace, List.mem_cons, List.not_mem_nil, or_false] at writes
          rcases writes with rfl | rfl | rfl | rfl | rfl | rfl
          · exact plainAllowed h (by decide) (by decide)
          · exact plainAllowed h (by decide) (by decide)
          · exact writeAllowed h (by decide) (by decide) (domain.pending slot (pendingMem (by simp [order])))
          · exact plainAllowed h (by decide) (by decide)
          · exact writeAllowed h (by decide) (by decide) (List.mem_cons_self)
          · exact plainAllowed h (by decide) (by decide)
      · exact ih (AssignIDs.clear slot links) (domain.clear slot) tail

theorem scanTrace_length (base : Baseline.Address) (b : Layout) (links : List Flag) :
    (scanTrace base b links).length ≤ 8 * links.length + 1 := by
  induction links with
  | nil => simp [scanTrace]
  | cons row tail ih =>
    cases bit : row.2 <;>
      simp only [scanTrace, rowTrace, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, bit, Bool.false_eq_true, if_false, if_true] at * <;> omega

theorem loopLength (base : Baseline.Address) (b : Layout) (credit : Nat) (links : List Flag)
    (unique : (links.map Prod.fst).Nodup) :
    (loopTrace base b credit links).length ≤
      (oldestFirst links).length * (9 * links.length + 13) + (9 * links.length + 9) := by
  induction credit generalizing links with
  | zero =>
    change 3 ≤ _
    omega
  | succ n ih =>
    unfold loopTrace
    have scanLen := scanTrace_length base b links
    cases order : oldestFirst links with
    | nil =>
      simp only [List.length_append, locateTrace, exitTrace, List.length_cons, List.length_nil]
      omega
    | cons slot rest =>
      have unique' : ((AssignIDs.clear slot links).map Prod.fst).Nodup := by simpa using unique
      have newOrder := clear_oldest_reduces order (oldestNodup unique)
      have tail := ih (AssignIDs.clear slot links) unique'
      rw [newOrder] at tail
      rw [show (AssignIDs.clear slot links).length = links.length by simp [AssignIDs.clear]] at tail
      simp only [List.length_append, locateTrace, commitTrace, List.length_cons,
        List.length_nil]
      rw [Nat.succ_mul rest.length (9 * links.length + 13)]
      omega

theorem workFits (base : Baseline.Address) (b : Layout) (credit : Nat) (links : List Flag)
    (unique : (links.map Prod.fst).Nodup) :
    (setupTrace base b ++ loopTrace base b credit links).length ≤ workBound links.length := by
  have loop := loopLength base b credit links unique
  have k := Nat.mul_le_mul_right (9 * links.length + 13) (oldestLength links)
  have improve : (links.length+1) * (9*links.length+13) ≤
      (links.length+1) * (12*links.length+20) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [List.length_append, setupTrace, List.length_cons, List.length_nil, workBound]
  rw [Nat.succ_mul] at improve
  omega

end Quic.AssignIDs.RISCV64
