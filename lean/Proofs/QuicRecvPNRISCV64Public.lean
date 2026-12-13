import Proofs.QuicRecvPNRISCV64Run

noncomputable section
namespace Quic.RecvPN.RISCV64

open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

structure SamePublic (l l' : Load .linuxRV) (g g' : Guest) : Prop where
  entry : l.actualEntry = l'.actualEntry
  stack : g.stack = g'.stack
  space : g.layout.space.base = g'.layout.space.base
  packet : g.layout.packet.base = g'.layout.packet.base
  seen : g.layout.seen.base = g'.layout.seen.base
  count : machineCount g = machineCount g'
  pn : machinePacket g = machinePacket g'
  ranges : (machineCount g).toNat ≤ 12 → machineRanges g = machineRanges g'

theorem comparison {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g')
    (keyEq : key model l g = key model l' g') : SamePublic l l' g g' := by
  have metadata := congrArg Public.ack keyEq
  change view model g = view model g' at metadata
  have count := congrArg ACKMetadata.count metadata
  change readWord (entryBytes g) (g.layout.space.base.toNat+72) =
    readWord (entryBytes g') (g'.layout.space.base.toNat+72) at count
  rw [← initialCount loaded, ← initialCount loaded'] at count
  have pn := congrArg ACKMetadata.pn metadata
  change readWord (entryBytes g) g.layout.packet.base.toNat = readWord (entryBytes g') g'.layout.packet.base.toNat at pn
  rw [← initialPacket loaded, ← initialPacket loaded'] at pn
  refine ⟨congrArg Public.entry keyEq, congrArg Public.stack keyEq, congrArg Public.space keyEq,
    congrArg Public.packet keyEq, congrArg Public.seen keyEq, BitVec.eq_of_toNat_eq count,
    BitVec.eq_of_toNat_eq pn, ?_⟩
  intro legal
  have ranges := congrArg ACKMetadata.ranges metadata
  change
    (if readWord (entryBytes g) (g.layout.space.base.toNat+72) ≤ capacity then
      decode (entryBytes g) g.layout.space.base.toNat (readWord (entryBytes g) (g.layout.space.base.toNat+72)) else []) =
    (if readWord (entryBytes g') (g'.layout.space.base.toNat+72) ≤ capacity then
      decode (entryBytes g') g'.layout.space.base.toNat (readWord (entryBytes g') (g'.layout.space.base.toNat+72)) else []) at ranges
  rw [← initialCount loaded, ← initialCount loaded', if_pos (show _ ≤ capacity from legal),
    if_pos (show _ ≤ capacity from count ▸ legal)] at ranges
  exact ranges

theorem SamePublic.frame {l l' : Load .linuxRV} {g g' : Guest}
    (same : SamePublic l l' g g') (off : Nat) : frameSlot g off = frameSlot g' off := by
  simp only [frameSlot,frameBase,same.stack]

theorem SamePublic.slot {l l' : Load .linuxRV} {g g' : Guest}
    (same : SamePublic l l' g g') (i : Nat) : slot g i = slot g' i := by
  unfold Quic.RecvPN.RISCV64.slot
  rw [same.space]

theorem publicRangeWords {l l' : Load .linuxRV} {g g' : Guest}
    (same : SamePublic l l' g g') (loaded : Loaded l g) (loaded' : Loaded l' g') (legal : (machineCount g).toNat ≤ 12) {i : Nat}
    (active : i < (machineCount g).toNat) : lowerWord g i = lowerWord g' i ∧ upperWord g i = upperWord g' i := by
  have i₁ : i < (machineRanges g).length := (rangesLength g).symm ▸ active
  have i₂ : i < (machineRanges g').length := by rw [rangesLength, ← same.count]; exact active
  have words := rangeWordsAt loaded legal i₁
  have words' := rangeWordsAt loaded' (same.count ▸ legal) i₂
  have rg := same.ranges legal
  have atIndex : (machineRanges g)[i] = (machineRanges g')[i] :=
    Option.some.inj (by
      have h := congrArg (fun r : List Range => r[i]?) rg
      simpa only [List.getElem?_eq_getElem i₁, List.getElem?_eq_getElem i₂] using h)
  exact ⟨BitVec.eq_of_toNat_eq (words.1.symm.trans ((congrArg Range.lo atIndex).trans words'.1)),
    BitVec.eq_of_toNat_eq (words.2.symm.trans ((congrArg Range.hi atIndex).trans words'.2))⟩

theorem choiceBounds (g : Guest) (i fuel : Nat) :
    let choice := scanChoice g i fuel
    (choice.2 = 150 ∧ choice.1 = i + fuel) ∨
      (choice.2 = 172 ∨ choice.2 = 132 ∨ choice.2 = 86) ∧ i ≤ choice.1 ∧ choice.1 < i + fuel := by
  induction fuel generalizing i with
  | zero => exact Or.inl ⟨rfl,(Nat.add_zero _).symm⟩
  | succ fuel ih =>
    unfold scanChoice
    split
    · have result := ih (i + 1)
      rcases result with ⟨off, idx⟩ | ⟨off, low, high⟩
      · exact Or.inl ⟨off, idx.trans (by omega)⟩
      · exact Or.inr ⟨off,by omega,by omega⟩
    · rename_i no
      rcases classificationOptions g i with above | seen | impossible | below
      · exact Or.inr ⟨Or.inr (Or.inl above),by omega,by omega⟩
      · exact Or.inr ⟨Or.inl seen,by omega,by omega⟩
      · exact False.elim (no impossible)
      · exact Or.inr ⟨Or.inr (Or.inr below),by omega,by omega⟩

theorem publicWalk {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g') (same : SamePublic l l' g g')
    (legal : (machineCount g).toNat ≤ 12) (i fuel : Nat) (bound : i + fuel ≤ (machineCount g).toNat) :
    scanChoice g i fuel = scanChoice g' i fuel ∧ walkEvents l g i fuel = walkEvents l' g' i fuel := by
  induction fuel generalizing i with
  | zero => exact ⟨rfl,by simp only [walkEvents,same.entry]⟩
  | succ n ih =>
    obtain ⟨lo, hi⟩ := publicRangeWords same loaded loaded' legal (i := i) (by omega)
    obtain ⟨tails,events⟩ := ih (i + 1) (by omega)
    constructor
    · simp only [scanChoice,classificationExit,same.pn,lo,hi,tails]
    · simp only [walkEvents, classificationEvents,classificationExit,endpointEvents,
        same.pn,lo,hi,same.entry,same.slot,events]
      rfl

theorem helperPublic {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g') (same : SamePublic l l' g g') :
    Linked.insertEntry l = Linked.insertEntry l' ∧ Linked.removeEntry l = Linked.removeEntry l' := by
  rw [(helperEntryOffsets loaded).1,(helperEntryOffsets loaded).2,
    (helperEntryOffsets loaded').1,(helperEntryOffsets loaded').2,same.entry]
  exact ⟨rfl,rfl⟩

theorem publicInsertEvents {l l' : Load .linuxRV} {g g' : Guest}
    (same : SamePublic l l' g g') (base : Linked.insertEntry l = Linked.insertEntry l') (i : Nat) :
    insertBodyEvents l g i = insertBodyEvents l' g' i := by
  have tail (j k fuel : Nat) :
      insertionTailEvents l g j k fuel = insertionTailEvents l' g' j k fuel := by
    induction fuel generalizing k with
    | zero =>
      simp only [insertionTailEvents, insertExitEvents, countExitEvents, leafReturnEvents, Image.base,
        base, same.slot, same.space]
    | succ n ih =>
      simp only [insertionTailEvents, insertMoveEvents, copyEvents, Image.base, base, same.slot, ih]
  simp only [insertBodyEvents,insertSetupEvents,insertRunEvents,insertEntryEvents,insertRouteEvents,
    leafReturnEvents,Image.base, insertCapacityEvents,insertSeedEvents,
    insertCursor,same.count,same.entry,same.space,same.frame,base,tail]

theorem publicRemoveEvents {l l' : Load .linuxRV} {g g' : Guest}
    (same : SamePublic l l' g g') (base : Linked.removeEntry l = Linked.removeEntry l') (i : Nat) :
    removeRunEvents l g i = removeRunEvents l' g' i := by
  have tail (j fuel : Nat) : removalTailEvents l g j fuel = removalTailEvents l' g' j fuel := by
    induction fuel generalizing j with
    | zero =>
      simp only [removalTailEvents,removeGuardEvents,removeExitEvents,countExitEvents,leafReturnEvents,
        Image.base,base,same.space]
    | succ n ih =>
      simp only [removalTailEvents,removeGuardEvents,removeMoveEvents,copyEvents,Image.base,base,same.slot,ih]
  simp only [removeRunEvents,removeEntryEvents,same.entry,same.count,same.space,same.frame,base,tail]

theorem publicActionEvents {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g') (same : SamePublic l l' g g')
    (legal : (machineCount g).toNat ≤ 12) (i off : Nat)
    (active : i < (machineCount g).toNat ∨ off = 150) :
    actionAt g i off = actionAt g' i off ∧ actionEvents l g i off = actionEvents l' g' i off := by
  obtain ⟨ins,rem⟩ := helperPublic loaded loaded' same
  have inEvents : insertBodyEvents l g i = insertBodyEvents l' g' i := publicInsertEvents same ins i
  by_cases seen : off = 172
  · simp [actionAt,actionEvents,seen]
  by_cases above : off = 132
  · have ok : i < (machineCount g).toNat := by omega
    obtain ⟨_,hi⟩ := publicRangeWords same loaded loaded' legal ok
    simp only [actionAt,actionEvents,if_neg seen,if_pos above,aboveEvents,aboveAdjacent,
      same.pn,same.slot,same.entry,hi,inEvents]
    constructor <;> first | rfl | trivial
  by_cases below : off = 86
  · by_cases next : i + 1 < (machineCount g).toNat
    · obtain ⟨_,hi⟩ := publicRangeWords same loaded loaded' legal next
      simp only [actionAt,actionEvents,if_neg seen,if_neg above,if_pos below,belowEvents,belowStartEvents,
        bridgeTestEvents,bridgeAdjacent,removeSetupEvents,same.count,same.pn,same.slot,same.entry,same.frame,hi,
        publicRemoveEvents same rem]
      constructor <;> first | rfl | trivial
    · have no' : ¬ i + 1 < (machineCount g').toNat := by rw [← same.count]; exact next
      simp only [actionAt,actionEvents,if_neg seen,if_neg above,if_pos below,belowEvents,belowStartEvents,
        next,no',false_and,if_false,same.slot,same.entry]
      constructor <;> first | rfl | trivial
  · simp only [actionAt,actionEvents,if_neg seen,if_neg above,if_neg below,same.entry,inEvents,and_self]

theorem publicAction {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g') (same : SamePublic l l' g g')
    (legal : (machineCount g).toNat ≤ 12) : bodyAction g = bodyAction g' := by
  obtain ⟨chosen,_⟩ := publicWalk loaded loaded' same legal 0 (machineCount g).toNat (by omega)
  let choice := scanChoice g 0 (machineCount g).toNat
  have bounds : choice.1 < (machineCount g).toNat ∨ choice.2 = 150 := by
    have h := choiceBounds g 0 (machineCount g).toNat
    exact h.elim (fun p => Or.inr p.1) (fun p => Or.inl (by simpa only [Nat.zero_add] using p.2.2))
  obtain ⟨action,_⟩ := publicActionEvents loaded loaded' same legal choice.1 choice.2 bounds
  have eq : scanChoice g' 0 (machineCount g').toNat = choice := by rw [← same.count,← chosen]
  unfold bodyAction
  rw [eq]
  exact action

theorem receiverPublic {l l' : Load .linuxRV} {g g' : Guest}
    (loaded : Loaded l g) (loaded' : Loaded l' g') (same : SamePublic l l' g g') :
    receiverEvents l g = receiverEvents l' g' := by
  have common : legalCount g = legalCount g' := by simp only [legalCount,same.count]
  by_cases legal : (machineCount g).toNat ≤ 12
  · obtain ⟨chosen,scan⟩ := publicWalk loaded loaded' same legal 0 (machineCount g).toNat (by omega)
    let choice := scanChoice g 0 (machineCount g).toNat
    have bounds : choice.1 < (machineCount g).toNat ∨ choice.2 = 150 := by
      have h := choiceBounds g 0 (machineCount g).toNat
      exact h.elim (fun p => Or.inr p.1) (fun p => Or.inl (by simpa only [Nat.zero_add] using p.2.2))
    obtain ⟨_,events⟩ := publicActionEvents loaded loaded' same legal choice.1 choice.2 bounds
    have eq : scanChoice g' 0 (machineCount g').toNat = choice := by rw [← same.count,← chosen]
    have u := publicAction loaded loaded' same legal
    have changed : actionEvents l g choice.1 choice.2 =
        actionEvents l' g' (scanChoice g' 0 (machineCount g').toNat).1
          (scanChoice g' 0 (machineCount g').toNat).2 := by rw [eq]; exact events
    have trace : walkEvents l g 0 (machineCount g).toNat = walkEvents l' g' 0 (machineCount g').toNat := by
      rw [← same.count]; exact scan
    unfold receiverEvents
    change _ = _
    rw [show scanChoice g 0 (machineCount g).toNat = choice from rfl]
    rw [trace]
    simp only [common, changed, u, statusEvents, spillEvents,setupEvents,overflowEvents,restoreEvents,publishEvents,
      same.entry,same.seen,same.frame,same.packet,same.space,same.count]
  · have no : legalCount g = false := by simp [legalCount,legal]
    have no' : legalCount g' = false := common.symm ▸ no
    simp only [receiverEvents,statusEvents,no,no',Bool.false_eq_true,if_false,spillEvents,setupEvents,overflowEvents,restoreEvents,
      same.entry,same.frame,same.count,same.packet,same.space]

theorem executionConfidential : ConfidentialTrace model := by
  intro l l' g g' es es' cs cs' t t' loaded loaded' ran ran' keyEq
  rw [(modelRun loaded ran).1,(modelRun loaded' ran').1]
  exact receiverPublic loaded loaded' (comparison loaded loaded' keyEq)

end Quic.RecvPN.RISCV64
