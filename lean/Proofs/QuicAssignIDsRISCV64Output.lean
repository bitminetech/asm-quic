import Proofs.QuicAssignIDsRISCV64Loop
import Proofs.QuicAssignIDsReference

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def slotFlags (input : Input) : List Flag := input.newestFirst.map fun s => (s.slot, s.id.isNone)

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

theorem requestedWritable {l : Load .linuxRV} {s : Guest}
    (slot : Nat) (member : slot ∈ requestedSlots s.input) :
    s.layout.idWord slot ∈ writeAddresses (key l s) :=
  writePending _ (pendingMem ((List.take_sublist _ _).subset member))

theorem assignCount {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (slots : List Nat) (opened : Nat) (m : RAMMachine)
    (initial : liveWord s m s.layout.openedWord = BitVec.ofNat 64 opened) :
    liveWord s (assignSlots s slots opened m) s.layout.openedWord =
      BitVec.ofNat 64 (opened + slots.length) := by
  induction slots generalizing opened m with
  | nil => simpa using initial
  | cons slot tail ih =>
    have same : liveWord s (applyPair s m slot (assignedWord s.input.server opened) (opened+1))
        s.layout.openedWord = BitVec.ofNat 64 (opened+1) :=
      liveWord_after_same e _ _ _ List.mem_cons_self
    have h := ih (opened+1) _ same
    simpa only [assignSlots, List.length_cons, Nat.add_assoc,
      show 1 + tail.length = tail.length + 1 by omega] using h

theorem assignLeavesID {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (slots : List Nat) {q : Nat} (hq : q < s.layout.streamCount)
    (inside : ∀ slot ∈ slots, slot < s.layout.streamCount)
    (writable : ∀ slot ∈ slots, s.layout.idWord slot ∈ writeAddresses (key l s))
    (outside : q ∉ slots) (opened : Nat) (m : RAMMachine) :
    liveWord s (assignSlots s slots opened m) (s.layout.idWord q) =
      liveWord s m (s.layout.idWord q) := by
  induction slots generalizing opened m with
  | nil => rfl
  | cons slot tail ih =>
    have hslot : q ≠ slot := fun eq => outside (List.mem_cons.mpr (.inl eq))
    change liveWord s (assignSlots s tail (opened+1)
      (applyPair s m slot (assignedWord s.input.server opened) (opened+1))) _ = _
    rw [ih (fun n hn => inside n (List.mem_cons_of_mem _ hn))
      (fun n hn => writable n (List.mem_cons_of_mem _ hn)) (fun hn => outside (List.mem_cons_of_mem _ hn))]
    exact readPairStreamOther e m (inside slot List.mem_cons_self) hq
      (by decide : idOffset + 8 ≤ streamSize) (.inl hslot) _ _ (writable slot List.mem_cons_self)

theorem assignID {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (slots : List Nat) (unique : slots.Nodup) (inside : ∀ slot ∈ slots, slot < s.layout.streamCount)
    (writable : ∀ slot ∈ slots, s.layout.idWord slot ∈ writeAddresses (key l s))
    (opened : Nat) (m : RAMMachine) (i : Nat) (hi : i < slots.length) :
    liveWord s (assignSlots s slots opened m) (s.layout.idWord slots[i]) =
      assignedWord s.input.server (opened + i) := by
  induction slots generalizing opened m i with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp unique
    have hhead := inside a List.mem_cons_self
    have write := writable a List.mem_cons_self
    have htail : ∀ slot ∈ rest, slot < s.layout.streamCount :=
      fun x hx => inside x (List.mem_cons_of_mem _ hx)
    have wtail : ∀ slot ∈ rest, s.layout.idWord slot ∈ writeAddresses (key l s) :=
      fun x hx => writable x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      change liveWord s (assignSlots s rest (opened+1)
        (applyPair s m a (assignedWord s.input.server opened) (opened+1))) (s.layout.idWord a) = _
      rw [assignLeavesID e rest hhead htail wtail hnot]
      exact readPairID e m hhead _ _ write
    | succ i =>
      have bound : i < rest.length := by simpa using hi
      rw [show opened + (i+1) = (opened + 1) + i by omega]
      exact ih hnodup htail wtail (opened+1)
        (applyPair s m a (assignedWord s.input.server opened) (opened+1)) i bound

theorem exactID {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    (assignment : Assignment) (member : assignment ∈ (reference s.input).assignments) :
    liveWord s (assignSlots s (requestedSlots s.input) s.input.opened m) (s.layout.idWord assignment.slot) =
      BitVec.ofNat 64 assignment.id := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem member
  obtain ⟨_, _, hid⟩ := assignment_at hi
  have slots := plannedSlots s.input
  have si : i < (requestedSlots s.input).length := by
    rw [← slots, List.length_map]
    exact hi
  have slot : (requestedSlots s.input)[i] = assignment.slot := by
    have eq : (requestedSlots s.input)[i]? = some assignment.slot := by
      rw [← slots, List.getElem?_map, List.getElem?_eq_getElem hi, heq]
      rfl
    rw [List.getElem?_eq_getElem si] at eq
    exact Option.some.inj eq
  have id : assignment.id = 4 * (s.input.opened + i) + if s.input.server then 1 else 0 := by
    rw [← heq, hid]
  rw [← slot, assignID e _ (requestedNodup e.wellFormed.valid) (requestedInside e.wellFormed)
    requestedWritable s.input.opened m i si, id]
  rfl

theorem patchByte {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    (a p v : Word) (writable : p ∈ writeAddresses (key l s))
    (fits : Fits s.layout.stateRegion p 8) (out : ¬ (Region.mk p 8).Contains a) :
    liveByte s (patchWord m (s.physicalAt p) v) a = liveByte s m a := by
  unfold liveByte
  rw [patchWord_outside]
  intro j hj eq
  have virtual := e.writableNoSynonym p writable a j hj (BitVec.eq_of_toNat_eq eq)
  apply out
  rw [virtual]
  apply containsByte (show Fits ⟨p, 8⟩ p 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩) _ hj
  exact Nat.le_trans fits.2 e.wellFormed.bValid

theorem assignByte {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (slots : List Nat) (inside : ∀ slot ∈ slots, slot < s.layout.streamCount)
    (writable : ∀ slot ∈ slots, s.layout.idWord slot ∈ writeAddresses (key l s))
    (opened : Nat) (m : RAMMachine) (a : Baseline.Address)
    (outID : ∀ slot ∈ slots, ¬ (Region.mk (s.layout.idWord slot) 8).Contains a)
    (outCount : slots ≠ [] → ¬ (Region.mk s.layout.openedWord 8).Contains a) :
    liveByte s (assignSlots s slots opened m) a = liveByte s m a := by
  induction slots generalizing opened m with
  | nil => rfl
  | cons slot tail ih =>
    have hs := inside slot List.mem_cons_self
    have hc := outCount (List.cons_ne_nil _ _)
    rw [assignSlots, ih (fun n hn => inside n (List.mem_cons_of_mem _ hn))
      (fun n hn => writable n (List.mem_cons_of_mem _ hn)) (opened+1)
      (applyPair s m slot (assignedWord s.input.server opened) (opened+1))
      (fun n hn => outID n (List.mem_cons_of_mem _ hn)) (fun _ => hc)]
    unfold applyPair
    rw [patchByte e _ a s.layout.openedWord _ List.mem_cons_self (fitsConn e.wellFormed (by decide)) hc,
        patchByte e _ a (s.layout.idWord slot) _ (writable slot List.mem_cons_self)
          (fitsStream e.wellFormed hs (by decide)) (outID slot List.mem_cons_self)]

theorem exactFrame {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (a : Baseline.Address)
    (outside : ∀ r ∈ changedWords s.layout (reference s.input), ¬ r.Contains a) :
    liveByte s (assignSlots s (requestedSlots s.input) s.input.opened m) a = liveByte s m a := by
  apply assignByte e _ (requestedInside e.wellFormed) requestedWritable
  · intro slot hs
    rw [← plannedSlots] at hs
    obtain ⟨assignment, belongs, eq⟩ := List.mem_map.mp hs
    rw [← eq]
    apply outside
    unfold changedWords
    have hr : Region.mk (s.layout.idWord assignment.slot) 8 ∈ (reference s.input).assignments.map
        (fun a => Region.mk (s.layout.idWord a.slot) 8) :=
      List.mem_map.mpr ⟨assignment, belongs, rfl⟩
    split <;> simp [hr]
  · intro nonempty
    apply outside
    unfold changedWords
    have notEmpty : (reference s.input).assignments.isEmpty = false := by
      cases h : (reference s.input).assignments with
      | nil => exact False.elim (nonempty (by rw [← plannedSlots, h]; rfl))
      | cons => rfl
    simp [notEmpty]

end Quic.AssignIDs.RISCV64
