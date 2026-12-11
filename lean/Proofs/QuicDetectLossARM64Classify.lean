import Proofs.QuicDetectLossARM64Scan

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private abbrev addr := instructionAddress
private def recordWord (s : State) (offset : Word) : Word := s.mem.read64 (value s 0#5 + offset)
private def recordNumber (s : State) : Word := s.mem.read64 (value s 0#5)

def selectedRecord (s : State) : Prop :=
  recordWord s 16 &&& 0x1000000 ≠ 0#64 ∧
    (recordWord s 16 >>> (16 : Nat)) &&& 255 = value s 20#5 ∧
    (recordNumber s).toNat ≤ (value s 25#5).toNat

instance (s : State) : Decidable (selectedRecord s) := by unfold selectedRecord; infer_instance

def recordLost (s : State) (now latest smooth : Word) : Prop :=
  ThresholdLoss now.toNat latest.toNat smooth.toNat (value s 25#5).toNat
    ⟨0, (recordNumber s).toNat, (recordWord s 8).toNat, false, false⟩

instance (s : State) (now latest smooth : Word) : Decidable (recordLost s now latest smooth) := by
  unfold recordLost ThresholdLoss
  infer_instance

/-- Classify a ring slot without modifying data, with all skipped cases
returning to the loop and both eligible cases retaining the record fields
needed by the next branch. -/
theorem classify_record (base : Word) (s : State) (now latest smooth : Word)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 67)
    (infoRead : s.mem.canRead (value s 0#5 + 16) 8 = true)
    (numberRead : s.mem.canRead (value s 0#5) 8 = true)
    (timeRead : s.mem.canRead (value s 0#5 + 8) 8 = true)
    (finiteNow : now.toNat < timerNone)
    (cutoffReady : value s 23#5 = wordCutoff now (wordDelay latest smooth)) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base (if selectedRecord s then if recordLost s now latest smooth then 91 else 84 else 55) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 9#5 = recordWord s 16 ∧
      (selectedRecord s → value t 10#5 = recordNumber s ∧ value t 11#5 = recordWord s 8) ∧
      ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → value t r = value s r := by
  let dead := recordWord s 16 &&& 0x1000000 = 0#64
  let wrong := (recordWord s 16 >>> (16 : Nat)) &&& 255 ≠ value s 20#5
  let tooHigh := (value s 25#5).toNat < (recordNumber s).toNat
  obtain ⟨a, liveRun, aPC, aMem, aSP, aLive, aInfo, aRegs⟩ :=
    live_space_guard base s image running pc infoRead
  change a.pc = addr base (if dead ∨ wrong then 55 else 73) at aPC
  have aPtr := aRegs 0#5 (by decide) (by decide)
  have aLargest := aRegs 25#5 (by decide) (by decide)
  by_cases excluded : dead ∨ wrong
  · have skipped : ¬ selectedRecord s := by
      intro yes
      exact excluded.elim yes.1 (fun bad => bad yes.2.1)
    rw [if_pos excluded] at aPC
    refine ⟨a, _, liveRun, ?_, aMem, aSP, aLive, aInfo, ?_, ?_⟩
    · rw [if_neg skipped]
      exact aPC
    · intro yes
      exact (skipped yes).elim
    · intro r h9 h10 _ _
      exact aRegs r h9 h10
  · rw [if_neg excluded] at aPC
    have aImage : HasImage base a.mem := by rw [aMem]; exact image
    have aNumber : a.mem.canRead (value a 0#5) 8 = true := by rw [aMem, aPtr]; exact numberRead
    have aSent : a.mem.canRead (value a 0#5 + 8) 8 = true := by rw [aMem, aPtr]; exact timeRead
    obtain ⟨b, pnRun, bPC, bMem, bSP, bLive, bNumber, bSent, bRegs⟩ :=
      largest_acknowledged_guard base a aImage aLive aPC aNumber (fun _ => aSent)
    rw [aMem, aPtr, aLargest] at bPC bSent
    have first := fetchedAppend base s a b _ _ liveRun pnRun
    have bInfo := (bRegs 9#5 (by decide) (by decide)).trans aInfo
    have bMemory := bMem.trans aMem
    have bStack := bSP.trans aSP
    have bNumber' : value b 10#5 = recordNumber s := by
      rw [aMem, aPtr] at bNumber
      exact bNumber
    have bOther (r : BitVec 5) (h9 : r ≠ 9#5) (h10 : r ≠ 10#5) (h11 : r ≠ 11#5) :
        value b r = value s r := (bRegs r h10 h11).trans (aRegs r h9 h10)
    change b.pc = addr base (if tooHigh then 55 else 77) at bPC
    by_cases high : tooHigh
    · rw [if_pos high] at bPC
      have skipped : ¬ selectedRecord s := by
        change (value s 25#5).toNat < (recordNumber s).toNat at high
        exact fun yes => (Nat.not_le_of_lt high) yes.2.2
      refine ⟨b, _, first, ?_, bMemory, bStack, bLive, bInfo, ?_, ?_⟩
      · rw [if_neg skipped]
        exact bPC
      · intro yes
        exact (skipped yes).elim
      · intro r h9 h10 h11 _
        exact bOther r h9 h10 h11
    · rw [if_neg high] at bPC
      have order : (recordNumber s).toNat ≤ (value s 25#5).toNat := Nat.le_of_not_gt high
      have chosen : selectedRecord s :=
        ⟨fun h => excluded (Or.inl h), Decidable.not_not.mp (fun h => excluded (Or.inr h)), order⟩
      have bSent' : value b 11#5 = recordWord s 8 := bSent high
      have bImage : HasImage base b.mem := by rw [bMemory]; exact image
      have bLargest := bOther 25#5 (by decide) (by decide) (by decide)
      have bCutoff : b.readReg64 (.gpr 23) = wordCutoff now (wordDelay latest smooth) :=
        (bOther 23#5 (by decide) (by decide) (by decide)).trans cutoffReady
      have bOrder : (value b 10#5).toNat ≤ (value b 25#5).toNat := by rw [bNumber', bLargest]; exact order
      obtain ⟨t, classRun, target, live, sp, mem, regs⟩ :=
        classifier_rfc base b now latest smooth bImage bLive bPC finiteNow bCutoff bOrder
      have condition : t.pc = addr base (if recordLost s now latest smooth then 91 else 84) := by
        unfold recordLost
        change t.pc = addr base (if ThresholdLoss now.toNat latest.toNat smooth.toNat (value b 25#5).toNat
          ⟨0, (value b 10#5).toNat, (value b 11#5).toNat, false, false⟩ then 91 else 84) at target
        rwa [bLargest, bNumber', bSent'] at target
      have whole := fetchedAppend base s b t _ _ first classRun
      refine ⟨t, _, whole, ?_, mem.trans bMemory, sp.trans bStack, live, ?_, ?_, ?_⟩
      · rw [if_pos chosen]
        exact condition
      · exact (regs 9#5 (by decide)).trans bInfo
      · intro _
        exact ⟨(regs 10#5 (by decide)).trans bNumber', (regs 11#5 (by decide)).trans bSent'⟩
      · intro r h9 h10 h11 h12
        exact (regs r h12).trans (bOther r h9 h10 h11)

end Quic.DetectLoss.ARM64
