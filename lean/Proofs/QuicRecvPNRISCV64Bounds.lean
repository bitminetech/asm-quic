import Proofs.QuicRecvPNRISCV64Run
import Proofs.QuicRecvPNRISCV64Public

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

private theorem insertTailLength (l : Load .linuxRV) (g : Guest) (i k fuel : Nat) :
    (insertionTailEvents l g i k fuel).length ≤ 10 * fuel + 11 := by
  induction fuel generalizing k with
  | zero => simp [insertionTailEvents, insertExitEvents, countExitEvents, leafReturnEvents]
  | succ fuel ih =>
    have h := ih (k - 1)
    simp only [insertionTailEvents,insertMoveEvents,copyEvents,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem removeTailLength (l : Load .linuxRV) (g : Guest) (i fuel : Nat) :
    (removalTailEvents l g i fuel).length ≤ 10 * fuel + 7 := by
  induction fuel generalizing i with
  | zero => simp [removalTailEvents, removeGuardEvents, removeExitEvents, countExitEvents, leafReturnEvents]
  | succ fuel ih =>
    have h := ih (i + 1)
    simp only [removalTailEvents,removeGuardEvents,removeMoveEvents,copyEvents,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem insertBodyLength (l : Load .linuxRV) (g : Guest) (i : Nat) :
    (insertBodyEvents l g i).length ≤ 150 := by
  have h := insertTailLength l g i (insertCursor g) (insertCursor g - i)
  have cap : insertCursor g ≤ 11 := Nat.min_le_right _ _
  have route : (insertRouteEvents l i).length ≤ 3 := by
    unfold insertRouteEvents
    split <;> simp +decide [leafReturnEvents]
  have seed : (insertCapacityEvents l g).length ≤ 2 := by
    unfold insertCapacityEvents
    split <;> simp +decide [leafReturnEvents]
  simp only [insertBodyEvents,insertRunEvents,insertSetupEvents,insertEntryEvents,insertSeedEvents,List.length_append,
    List.length_cons,List.length_nil]
  split <;> simp only [List.length_append,List.length_nil,List.length_cons] <;> omega

private theorem removeBodyLength (l : Load .linuxRV) (g : Guest)
    (legal : (machineCount g).toNat ≤ 12) (i : Nat) :
    (removeRunEvents l g i).length ≤ 135 := by
  have h := removeTailLength l g i ((machineCount g).toNat - i - 1)
  simp only [removeRunEvents,removeEntryEvents,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem bodyLength (l : Load .linuxRV) (g : Guest) (i off : Nat)
    (legal : (machineCount g).toNat ≤ 12) :
    (actionEvents l g i off).length ≤ 160 := by
  have insertion := insertBodyLength l g i
  have removing := removeBodyLength l g legal (i + 1)
  unfold actionEvents
  split
  · decide
  split
  · have above : (aboveEvents l g i).length ≤ 4 := by
      unfold aboveEvents
      split <;> simp +decide [leafReturnEvents]
    simp only [List.length_append]
    split
    · simp only [List.length_nil]
      omega
    · omega
  split
  · unfold belowEvents
    simp only [belowStartEvents,List.length_append,List.length_cons,List.length_nil]
    split
    · simp only [bridgeTestEvents,List.length_append,List.length_cons,List.length_nil]
      split <;> simp only [removeSetupEvents,List.length_append,List.length_cons,List.length_nil] <;> omega
    · simp
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem receiverLengths (l : Load .linuxRV) (g : Guest) :
    (receiverEvents l g).length ≤ 512 ∧ (receiverCalls l g).length ≤ 1 := by
  let choice := scanChoice g 0 (machineCount g).toNat
  have saved : (spillEvents l g 13).length = 13 := by simp [spillEvents]
  have restored : (restoreEvents l g 13).length = 13 := by simp [restoreEvents]
  have guard : (overflowEvents l g).length ≤ 2 := by unfold overflowEvents; split <;> simp +decide [leafReturnEvents]
  have report : (publishEvents l g (seenAction (bodyAction g))).length ≤ 2 := by
    unfold publishEvents
    split <;> simp +decide [leafReturnEvents]
  have result : (statusEvents l (legalCount g)).length ≤ 2 := by
    unfold statusEvents
    split <;> simp +decide [leafReturnEvents]
  constructor
  · unfold receiverEvents
    simp only [List.length_append,List.length_cons,List.length_nil,setupEvents,saved,restored]
    split
    · rename_i good
      have legal : (machineCount g).toNat ≤ 12 := of_decide_eq_true good
      have scan := walkLength l g 0 (machineCount g).toNat
      have body := bodyLength l g choice.1 choice.2 legal
      simp only [List.length_append]
      change _ + ((walkEvents l g 0 (machineCount g).toNat).length +
        (actionEvents l g choice.1 choice.2).length + _) + _ + _ + _ ≤ _
      omega
    · simp only [List.length_nil]
      omega
  · unfold receiverCalls
    dsimp only
    split
    · unfold actionCalls
      split
      · decide
      · split
        · split <;> simp
        · split
          · unfold belowCalls
            split <;> simp
          · simp
    · decide

theorem executionTerm : Terminates model := by
  constructor
  · intro l g loaded
    obtain ⟨t, proof⟩ := runReceiver loaded
    exact ⟨_,_,{g with machine := t},t,rfl,proof.execution⟩
  · intro l g es cs t loaded ran
    rw [(modelRun loaded ran).1,(modelRun loaded ran).2.1]
    exact receiverLengths l g

end Quic.RecvPN.RISCV64
