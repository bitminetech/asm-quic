import Proofs.QuicAssignIDsARM64Output

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem readFixed (k : Public) {a : Address}
    (h : a ∈ [k.layout.offset, address k.layout.state streamTableOffset, k.layout.openedWord,
      address k.layout.conn roleOffset, address k.layout.conn peerLimitOffset,
      address k.layout.conn headOffset]) : a ∈ readAddresses k := List.mem_append_left _ h

theorem readRow (k : Public) {row : Flag} (h : row ∈ k.links) {a : Address}
    (ha : a ∈ [k.layout.idWord row.1, address (k.layout.stream row.1) nextOffset]) :
    a ∈ readAddresses k := List.mem_append_right _ (List.mem_flatMap.mpr ⟨row, h, ha⟩)

theorem writePending (k : Public) {slot : Nat} (h : (slot,true) ∈ k.links) :
    k.layout.idWord slot ∈ writeAddresses k :=
  List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(slot,true), h, rfl⟩)

theorem fetchFits {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {i : Nat} (hi : i < words.length) :
    Fits (codeRegion os.profile (key (os := os) l s)) (site l.actualEntry i) 4 := by
  have bound : l.actualEntry.toNat + fetchExtent os.profile ≤ 2^64 := h.geometry.validCode
  have extent : fetchExtent os.profile = 116 := by cases os <;> rfl
  have h_i : i < 29 := hi
  change l.actualEntry.toNat ≤ (site l.actualEntry i).toNat ∧
    (site l.actualEntry i).toNat + 4 ≤ l.actualEntry.toNat + fetchExtent os.profile
  unfold site
  rw [addressNat (by omega)]
  omega

theorem idleAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {i : Nat} (hi : i < words.length) :
    Allowed os.profile (key (os := os) l s) (idle l.actualEntry i) := by
  refine ⟨(by decide : 0 < 4), fetchFits h hi, ?_, ?_⟩
  all_goals intro _ _ he; contradiction

theorem readAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {i : Nat} (hi : i < words.length) {a : Address}
    (admitted : a ∈ readAddresses (key (os := os) l s)) :
    Allowed os.profile (key (os := os) l s) (readAt l.actualEntry i a) := by
  refine ⟨(by decide : 0 < 4), fetchFits h hi, ?_, ?_⟩
  · intro addr n eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact .inl ⟨admitted, rfl, readFits l s.machine.sp h.wellFormed admitted⟩
  · intro _ _ he
    contradiction

theorem writeAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {i : Nat} (hi : i < words.length) {a : Address}
    (admitted : a ∈ writeAddresses (key (os := os) l s)) :
    Allowed os.profile (key (os := os) l s) (writeAt l.actualEntry i a) := by
  refine ⟨(by decide : 0 < 4), fetchFits h hi, ?_, ?_⟩
  · intro _ _ he
    contradiction
  · intro addr n eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨admitted, rfl, writeFits l s.machine.sp h.wellFormed admitted⟩

theorem setupAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) (e : Access) (member : e ∈ setupTrace l.actualEntry s.layout) :
    Allowed os.profile (key (os := os) l s) e := by
  simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact idleAllowed h (by decide) | exact readAllowed h (by decide) (readFixed _ (by simp [key, publicKey]))

structure Domains (k : Public) (links : List Flag) : Prop where
  id : ∀ row ∈ links, k.layout.idWord row.1 ∈ readAddresses k
  next : ∀ row ∈ links, address (k.layout.stream row.1) nextOffset ∈ readAddresses k
  pending : ∀ slot, (slot,true) ∈ links → k.layout.idWord slot ∈ writeAddresses k

theorem Domains.clear {k : Public} {links : List Flag} (h : Domains k links) (slot : Nat) :
    Domains k (AssignIDs.clear slot links) := by
  constructor
  · intro row belongs
    obtain ⟨orig, mem, eq, _⟩ := clearMem belongs
    exact eq ▸ h.id orig mem
  · intro row belongs
    obtain ⟨orig, mem, eq, _⟩ := clearMem belongs
    exact eq ▸ h.next orig mem
  · intro row belongs
    obtain ⟨⟨v, flag⟩, mem, eq, available⟩ := clearMem belongs
    change v = row at eq
    have bit : flag = true := available rfl
    subst v
    subst flag
    exact h.pending row mem

theorem rowAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {links : List Flag} (domain : Domains (key (os := os) l s) links)
    {row : Flag} (hr : row ∈ links) {event : Access}
    (he : event ∈ rowTrace l.actualEntry s.layout row) :
    Allowed os.profile (key (os := os) l s) event := by
  cases bit : row.2 <;>
    simp only [rowTrace, bit, Bool.false_eq_true, if_false, if_true, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact idleAllowed h (by decide) | exact readAllowed h (by decide) (domain.id row hr) |
        exact readAllowed h (by decide) (domain.next row hr)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact idleAllowed h (by decide) | exact readAllowed h (by decide) (domain.id row hr) |
        exact readAllowed h (by decide) (domain.next row hr)

theorem loopAllowed {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) (credit : Nat) (links : List Flag)
    (domain : Domains (key (os := os) l s) links) {event : Access}
    (member : event ∈ loopTrace l.actualEntry s.layout credit links) :
    Allowed os.profile (key (os := os) l s) event := by
  have classify (links : List Flag) (domain : Domains (key (os := os) l s) links) (event : Access)
      (he : event ∈ guardTrace l.actualEntry ++ locatorTrace l.actualEntry s.layout ++
        scanTrace l.actualEntry s.layout links ++ [idle l.actualEntry 20]) :
      Allowed os.profile (key (os := os) l s) event := by
    simp only [guardTrace, locatorTrace, scanTrace, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | scan
    · exact idleAllowed h (by decide)
    · exact idleAllowed h (by decide)
    · exact readAllowed h (by decide) (readFixed _ (by simp [key, publicKey]))
    · exact idleAllowed h (by decide)
    · rcases scan with (rows | rfl | rfl) | rfl
      · obtain ⟨row, hr, he⟩ := List.mem_flatMap.mp rows
        exact rowAllowed h domain hr he
      all_goals exact idleAllowed h (by decide)
  induction credit generalizing links with
  | zero =>
    simp only [loopTrace, guardTrace, exitTrace, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact idleAllowed h (by decide)
  | succ n ih =>
    unfold loopTrace at member
    cases order : oldestFirst links with
    | nil =>
      rw [order] at member
      rcases List.mem_append.mp member with body | exit
      · exact classify links domain event body
      · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
        rcases exit with rfl | rfl <;> exact idleAllowed h (by decide)
    | cons slot rest =>
      rw [order] at member
      rcases List.mem_append.mp member with front | tail
      · rcases List.mem_append.mp front with body | writes
        · exact classify links domain event body
        · simp only [commitTrace, List.mem_cons, List.not_mem_nil, or_false] at writes
          rcases writes with rfl | rfl | rfl | rfl | rfl | rfl
          · exact readAllowed h (by decide) (readFixed _ (by simp [key, publicKey]))
          · exact idleAllowed h (by decide)
          · exact writeAllowed h (by decide) (domain.pending slot (pendingMem (by simp [order])))
          · exact idleAllowed h (by decide)
          · exact writeAllowed h (by decide) (List.mem_cons_self)
          · exact idleAllowed h (by decide)
      · exact ih (AssignIDs.clear slot links) (domain.clear slot) tail

theorem oldestLength (links : List Flag) : (oldestFirst links).length ≤ links.length := by
  have := (pendingSublist links.reverse).length_le
  simpa [oldestFirst] using this

theorem loopLength (base : Address) (b : Layout) (credit : Nat) (links : List Flag)
    (unique : (links.map Prod.fst).Nodup) :
    (loopTrace base b credit links).length ≤
      (oldestFirst links).length * (9 * links.length + 13) + (9 * links.length + 9) := by
  induction credit generalizing links with
  | zero =>
    change 4 ≤ _
    omega
  | succ n ih =>
    unfold loopTrace
    have scanLen := scanTrace_length base b links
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
      simp only [List.length_append, guardTrace, locatorTrace, commitTrace, List.length_cons,
        List.length_nil]
      rw [Nat.succ_mul rest.length (9 * links.length + 13)]
      omega

theorem workFits (base : Address) (b : Layout) (credit : Nat) (links : List Flag)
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

end Quic.AssignIDs.ARM64
