import Proofs.QuicAssignIDsX86Loop
import Proofs.QuicAssignIDsAccess

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem fetchFits {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {i n : Nat} (width : 0 < n) (hi : offsets[i]?.getD 0 + n ≤ 107) :
    Fits (codeRegion os.profile (key (os := os) l s)) (site l.actualEntry i) n := by
  have bound : l.actualEntry.toNat + fetchExtent os.profile ≤ 2^64 := h.geometry.validCode
  have extent : fetchExtent os.profile = 107 := by cases os <;> rfl
  change l.actualEntry.toNat ≤ (site l.actualEntry i).toNat ∧
    (site l.actualEntry i).toNat + n ≤ l.actualEntry.toNat + fetchExtent os.profile
  unfold site
  rw [addressNat (by omega)]
  omega

theorem idleAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {i n : Nat} (width : 0 < n) (hi : offsets[i]?.getD 0 + n ≤ 107) :
    Allowed os.profile (key (os := os) l s) (idle l.actualEntry i n) := by
  refine ⟨width, fetchFits h width hi, ?_, ?_⟩
  all_goals intro _ _ he; contradiction

theorem readAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {i n : Nat} (width : 0 < n) (hi : offsets[i]?.getD 0 + n ≤ 107)
    {a : Address} (admitted : a ∈ readAddresses (key (os := os) l s)) :
    Allowed os.profile (key (os := os) l s) (readAt l.actualEntry i n a) := by
  refine ⟨width, fetchFits h width hi, ?_, ?_⟩
  · intro addr bytes eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact .inl ⟨admitted, rfl, readFits l s.machine.regs.rsp h.wellFormed admitted⟩
  · intro _ _ he
    contradiction

theorem writeAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {i n : Nat} (width : 0 < n) (hi : offsets[i]?.getD 0 + n ≤ 107)
    {a : Address} (admitted : a ∈ writeAddresses (key (os := os) l s)) :
    Allowed os.profile (key (os := os) l s) (writeAt l.actualEntry i n a) := by
  refine ⟨width, fetchFits h width hi, ?_, ?_⟩
  · intro _ _ he
    contradiction
  · intro addr bytes eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨admitted, rfl, writeFits l s.machine.regs.rsp h.wellFormed admitted⟩

theorem returnAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) :
    Allowed os.profile (key (os := os) l s) (readAt l.actualEntry 26 1 s.machine.regs.rsp) := by
  refine ⟨(by decide : 0 < 1), fetchFits h (i := 26) (n := 1) (by decide) (by decide), ?_, ?_⟩
  · intro addr bytes eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    right
    cases os <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · intro _ _ he
    contradiction

theorem setupAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) (e : Access) (member : e ∈ setupTrace l.actualEntry s.layout) :
    Allowed os.profile (key (os := os) l s) e := by
  simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    first | exact idleAllowed h (by decide) (by decide)
          | exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))

theorem rowAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) {links : List Flag} (domain : Domains (key (os := os) l s) links)
    {row : Flag} (hr : row ∈ links) {event : Access}
    (he : event ∈ rowTrace l.actualEntry s.layout row) :
    Allowed os.profile (key (os := os) l s) event := by
  cases bit : row.2 <;>
    simp only [rowTrace, bit, Bool.false_eq_true, if_false, if_true, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact idleAllowed h (by decide) (by decide)
            | exact readAllowed h (by decide) (by decide) (domain.id row hr)
            | exact readAllowed h (by decide) (by decide) (domain.next row hr)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact idleAllowed h (by decide) (by decide)
            | exact readAllowed h (by decide) (by decide) (domain.id row hr)
            | exact readAllowed h (by decide) (by decide) (domain.next row hr)

theorem loopAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) (credit : Nat) (links : List Flag)
    (domain : Domains (key (os := os) l s) links) {event : Access}
    (member : event ∈ loopTrace l.actualEntry s.machine.regs.rsp s.layout credit links) :
    Allowed os.profile (key (os := os) l s) event := by
  have classify (links : List Flag) (domain : Domains (key (os := os) l s) links) (event : Access)
      (he : event ∈ guardTrace l.actualEntry s.layout ++ locatorTrace l.actualEntry s.layout ++
        scanTrace l.actualEntry s.layout links ++ [idle l.actualEntry 17 3, idle l.actualEntry 18 2]) :
      Allowed os.profile (key (os := os) l s) event := by
    simp only [guardTrace, locatorTrace, scanTrace, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | scan
    · exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))
    · exact idleAllowed h (by decide) (by decide)
    · exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))
    · exact idleAllowed h (by decide) (by decide)
    · rcases scan with (rows | rfl | rfl) | rfl | rfl
      · obtain ⟨row, hr, he⟩ := List.mem_flatMap.mp rows
        exact rowAllowed h domain hr he
      all_goals exact idleAllowed h (by decide) (by decide)
  have exit (event : Access) (he : event ∈ exitTrace l.actualEntry s.machine.regs.rsp) :
      Allowed os.profile (key (os := os) l s) event := by
    rcases List.mem_cons.mp he with rfl | hr
    · exact idleAllowed h (by decide) (by decide)
    · rw [List.mem_singleton] at hr
      subst event
      exact returnAllowed h
  induction credit generalizing links with
  | zero =>
    change event ∈ guardTrace l.actualEntry s.layout ++
      exitTrace l.actualEntry s.machine.regs.rsp at member
    rcases List.mem_append.mp member with he | he
    · simp only [guardTrace, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))
      · exact idleAllowed h (by decide) (by decide)
    · exact exit _ he
  | succ n ih =>
    unfold loopTrace at member
    cases order : oldestFirst links with
    | nil =>
      rw [order] at member
      rcases List.mem_append.mp member with front | tail
      · exact classify _ domain _ front
      · exact exit _ tail
    | cons slot tail =>
      rw [order] at member
      rcases List.mem_append.mp member with front | rest
      · rcases List.mem_append.mp front with before | commitEvent
        · exact classify _ domain _ before
        · have hp : (slot,true) ∈ links := pendingMem (by simp [order])
          simp only [commitTrace, List.mem_cons, List.not_mem_nil, or_false] at commitEvent
          rcases commitEvent with rfl | rfl | rfl | rfl | rfl | rfl
          · exact idleAllowed h (by decide) (by decide)
          · exact readAllowed h (by decide) (by decide) (readFixed _ (by simp [key, publicKey]))
          · exact writeAllowed h (by decide) (by decide) (domain.pending _ hp)
          · exact idleAllowed h (by decide) (by decide)
          · exact writeAllowed h (by decide) (by decide) List.mem_cons_self
          · exact idleAllowed h (by decide) (by decide)
      · exact ih _ (domain.clear slot) rest

theorem scanTraceLength (base : Address) (b : Layout) (links : List Flag) :
    (scanTrace base b links).length ≤ 9 * links.length + 2 := by
  induction links with
  | nil => change 2 ≤ 2; decide
  | cons row tail ih =>
    have rowLen : (rowTrace base b row).length ≤ 9 := by
      unfold rowTrace
      cases row.2 <;> simp
    simp only [scanTrace, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem loopLength (base stack : Address) (b : Layout) (credit : Nat) (links : List Flag)
    (unique : (links.map Prod.fst).Nodup) :
    (loopTrace base stack b credit links).length ≤
      (oldestFirst links).length * (9 * links.length + 14) + (9 * links.length + 10) := by
  induction credit generalizing links with
  | zero => change 4 ≤ _; omega
  | succ n ih =>
    unfold loopTrace
    have scanLen := scanTraceLength base b links
    cases order : oldestFirst links with
    | nil =>
      simp only [List.length_append, guardTrace, locatorTrace, exitTrace, List.length_cons, List.length_nil]
      omega
    | cons slot rest =>
      have unique' : ((AssignIDs.clear slot links).map Prod.fst).Nodup := by simpa using unique
      have newOrder := clear_oldest_reduces order (oldestNodup unique)
      have tail := ih (AssignIDs.clear slot links) unique'
      rw [newOrder] at tail
      rw [show (AssignIDs.clear slot links).length = links.length by simp [AssignIDs.clear]] at tail
      simp only [List.length_append, guardTrace, locatorTrace, commitTrace, List.length_cons, List.length_nil]
      rw [Nat.succ_mul rest.length (9 * links.length + 14)]
      omega

theorem workFits (base stack : Address) (b : Layout) (credit : Nat) (links : List Flag)
    (unique : (links.map Prod.fst).Nodup) :
    (setupTrace base b ++ loopTrace base stack b credit links).length ≤ workBound links.length := by
  have loop := loopLength base stack b credit links unique
  have k := Nat.mul_le_mul_right (9 * links.length + 14) (oldestLength links)
  have improve : (links.length+1) * (9*links.length+14) ≤ (links.length+1) * (12*links.length+20) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [List.length_append, setupTrace, List.length_cons, List.length_nil, workBound]
  rw [Nat.succ_mul] at improve
  omega

end Quic.AssignIDs.X86_64
