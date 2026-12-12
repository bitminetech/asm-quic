import Proofs.QuicAssignIDsX86Memory

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (roundtrip_readSize_writeSize_q)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def assignedWord (server : Bool) (count : Nat) : Word :=
  BitVec.ofNat 64 (4 * count + if server then 1 else 0)

def assignSlots (b : Layout) (server : Bool) : List Nat → Nat → Mem → Mem
  | [], _, m => m
  | slot :: rest, count, m =>
    assignSlots b server rest (count+1) (applyPair b m slot (assignedWord server count) (count+1))

theorem assignCount (b : Layout) (server : Bool) (slots : List Nat) (opened : Nat)
    (m : Mem) (initial : m.readSize .q b.openedWord = BitVec.ofNat 64 opened) :
    (assignSlots b server slots opened m).readSize .q b.openedWord =
      BitVec.ofNat 64 (opened + slots.length) := by
  induction slots generalizing opened m with
  | nil => simpa using initial
  | cons slot tail ih =>
    have h := ih (opened+1) (applyPair b m slot (assignedWord server opened) (opened+1))
      (roundtrip_readSize_writeSize_q _ _ _)
    simpa only [assignSlots, List.length_cons, Nat.add_assoc,
      show 1 + tail.length = tail.length + 1 by omega] using h

theorem assignLeavesID {b : Layout} {input : Input} (wf : WellFormed b input)
    (server : Bool) (slots : List Nat) {q : Nat} (hq : q < b.streamCount)
    (inside : ∀ slot ∈ slots, slot < b.streamCount) (outside : q ∉ slots)
    (opened : Nat) (m : Mem) :
    (assignSlots b server slots opened m).readSize .q (b.idWord q) = m.readSize .q (b.idWord q) := by
  induction slots generalizing opened m with
  | nil => rfl
  | cons slot tail ih =>
    have hslot : q ≠ slot := fun eq => outside (List.mem_cons.mpr (.inl eq))
    change (assignSlots b server tail (opened+1) (applyPair b m slot (assignedWord server opened) (opened+1))).readSize .q _ = _
    rw [ih (fun n hn => inside n (List.mem_cons_of_mem _ hn))
      (fun hn => outside (List.mem_cons_of_mem _ hn))]
    exact readPairStreamOther wf m (inside slot List.mem_cons_self) hq
      (by decide : idOffset + 8 ≤ streamSize) (.inl hslot) _ _

theorem assignID {b : Layout} {input : Input} (wf : WellFormed b input)
    (server : Bool) (slots : List Nat) (unique : slots.Nodup) (inside : ∀ slot ∈ slots, slot < b.streamCount)
    (opened : Nat) (m : Mem) (i : Nat) (hi : i < slots.length) :
    (assignSlots b server slots opened m).readSize .q (b.idWord slots[i]) = assignedWord server (opened+i) := by
  induction slots generalizing opened m i with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp unique
    have hhead := inside a List.mem_cons_self
    have htail : ∀ slot ∈ rest, slot < b.streamCount :=
      fun x hx => inside x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      change (assignSlots b server rest (opened+1) (applyPair b m a (assignedWord server opened) (opened+1))).readSize .q
        (b.idWord a) = assignedWord server opened
      rw [assignLeavesID wf server rest hhead htail hnot]
      exact readPairID wf m hhead _ _
    | succ i =>
      have bound : i < rest.length := by simpa using hi
      rw [show opened + (i+1) = (opened+1)+i by omega]
      exact ih hnodup htail (opened+1) (applyPair b m a (assignedWord server opened) (opened+1)) i bound

theorem assignByte {b : Layout} {input : Input} (wf : WellFormed b input)
    (server : Bool) (slots : List Nat) (inside : ∀ slot ∈ slots, slot < b.streamCount)
    (opened : Nat) (m : Mem) (a : Address)
    (outID : ∀ slot ∈ slots, ¬ (Region.mk (b.idWord slot) 8).Contains a)
    (outCount : slots ≠ [] → ¬ (Region.mk b.openedWord 8).Contains a) :
    (assignSlots b server slots opened m).read a = m.read a := by
  induction slots generalizing opened m with
  | nil => rfl
  | cons slot tail ih =>
    have hs := inside slot List.mem_cons_self
    have hc := outCount (List.cons_ne_nil _ _)
    rw [assignSlots, ih (fun n hn => inside n (List.mem_cons_of_mem _ hn)) (opened+1)
      (applyPair b m slot (assignedWord server opened) (opened+1))
      (fun n hn => outID n (List.mem_cons_of_mem _ hn)) (fun _ => hc)]
    exact bytePair wf m hs _ (outID slot List.mem_cons_self) hc

def requestedSlots (input : Input) : List Nat :=
  (oldestFirst (slotFlags input)).take (input.peerLimit.val - input.opened)

theorem requestedSlots_eq (input : Input) :
    requestedSlots input = (eligible input).map Stream.slot := by
  rw [requestedSlots, slotFlags, ← pending_slots, ← List.map_take]
  rfl

theorem plannedSlots (input : Input) :
    (reference input).assignments.map Assignment.slot = requestedSlots input := by
  rw [requestedSlots_eq]
  apply List.ext_getElem
  · simp [reference, eligible, pending]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_map]
    exact (assignment_at (by simpa using h1)).2.1

theorem requestedNodup {input : Input} (h : Valid input) : (requestedSlots input).Nodup := by
  apply (oldestNodup ?_).sublist (List.take_sublist _ _)
  simpa [slotFlags, List.map_map, Function.comp_def] using h.2.2

theorem requestedInside {b : Layout} {input : Input} (wf : WellFormed b input)
    (slot : Nat) (member : slot ∈ requestedSlots input) : slot < b.streamCount := by
  have oldest := pendingMem ((List.take_sublist _ _).subset member)
  obtain ⟨row, hr, eq⟩ := List.mem_map.mp oldest
  rw [← show row.slot = slot from congrArg Prod.fst eq]
  exact wf.slots row hr

theorem exactID {b : Layout} {input : Input} (wf : WellFormed b input) (m : Mem)
    (assignment : Assignment) (member : assignment ∈ (reference input).assignments) :
    (assignSlots b input.server (requestedSlots input) input.opened m).readSize .q (b.idWord assignment.slot) =
      BitVec.ofNat 64 assignment.id := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem member
  obtain ⟨he, _, hid⟩ := assignment_at hi
  have slots := plannedSlots input
  have si : i < (requestedSlots input).length := by
    rw [← slots, List.length_map]
    exact hi
  have slot : (requestedSlots input)[i] = assignment.slot := by
    have eq : (requestedSlots input)[i]? = some assignment.slot := by
      rw [← slots, List.getElem?_map, List.getElem?_eq_getElem hi, heq]
      rfl
    rw [List.getElem?_eq_getElem si] at eq
    exact Option.some.inj eq
  have id : assignment.id = 4 * (input.opened + i) + if input.server then 1 else 0 := by
    rw [← heq, hid]
  rw [← slot, assignID wf input.server _ (requestedNodup wf.valid) (requestedInside wf)
    input.opened m i si, id]
  rfl

theorem exactFrame {b : Layout} {input : Input} (wf : WellFormed b input)
    (m : Mem) (a : Address)
    (outside : ∀ r ∈ changedWords b (reference input), ¬ r.Contains a) :
    (assignSlots b input.server (requestedSlots input) input.opened m).read a = m.read a := by
  apply assignByte wf input.server _ (requestedInside wf)
  · intro slot hs
    rw [← plannedSlots] at hs
    obtain ⟨assignment, belongs, eq⟩ := List.mem_map.mp hs
    rw [← eq]
    apply outside
    unfold changedWords
    have hr : Region.mk (b.idWord assignment.slot) 8 ∈ (reference input).assignments.map
        (fun a => Region.mk (b.idWord a.slot) 8) :=
      List.mem_map.mpr ⟨assignment, belongs, rfl⟩
    split <;> simp [hr]
  · intro nonempty
    apply outside
    unfold changedWords
    have notEmpty : (reference input).assignments.isEmpty = false := by
      cases h : (reference input).assignments with
      | nil => exact False.elim (nonempty (by rw [← plannedSlots, h]; rfl))
      | cons => rfl
    simp [notEmpty]

end Quic.AssignIDs.X86_64
