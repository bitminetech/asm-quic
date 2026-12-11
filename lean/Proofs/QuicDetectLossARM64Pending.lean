import Proofs.QuicDetectLossARM64SavedFrame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev addr := instructionAddress

/-- Execute the pending-packet path through the next loop head. The selected
timer word agrees with projection of the unbounded Appendix A.10 minimum. -/
theorem retain_pending_timer (base : Word) (s : State) (latest smooth : Word)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 84)
    (delayReady : value s 22#5 = wordDelay latest smooth)
    (readTimer : s.mem.canRead (value s 21#5 + 56) 8 = true)
    (writeTimer : s.mem.canWrite (value s 21#5 + 56) 8 = true)
    (separate : Separated base (4 * words.length) (value s 21#5 + 56) 8)
    (old : Option Nat)
    (timerReady : (s.mem.read64 (value s 21#5 + 56)).toNat = encodeLossTime old) :
    let timer := value s 21#5 + 56
    let sent := value s 11#5
    let delay := value s 22#5
    let overflow := 2^64 ≤ sent.toNat + delay.toNat
    let new := retainDeadline latest smooth (s.mem.read64 timer) sent
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem = (if overflow then s.mem else s.mem.write64 timer new) ∧
      (t.mem.read64 timer).toNat =
        encodeLossTime (earliest old (sent.toNat + lossDelay latest.toNat smooth.toNat)) ∧
      ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → value t r = value s r := by
  let timer := value s 21#5 + 56
  let sent := value s 11#5
  let delay := value s 22#5
  let overflow := 2^64 ≤ sent.toNat + delay.toNat
  let new := retainDeadline latest smooth (s.mem.read64 timer) sent
  have correct := retainDeadline_correct latest smooth (s.mem.read64 timer) sent old timerReady
  obtain ⟨a, gate, aPC, aLive, aSP, aMem, aSum, aReg⟩ := pending_guard base s image running pc
  change a.pc = addr base (if overflow then 55 else 86) at aPC
  change value a 11#5 = sent + delay at aSum
  have aImage : HasImage base a.mem := by rw [aMem]; exact image
  by_cases over : overflow
  · rw [if_pos over] at aPC
    have bound : timerNone ≤ sent.toNat + lossDelay latest.toNat smooth.toNat := by
      have projected := word_delay_projection latest smooth
      rw [← delayReady] at projected
      have h := Nat.min_le_left (lossDelay latest.toNat smooth.toNat) timerNone
      change 2^64 ≤ sent.toNat + delay.toNat at over
      have projection : delay.toNat ≤ lossDelay latest.toNat smooth.toNat := projected ▸ h
      unfold timerNone
      omega
    have dead : (wordPending sent (wordDelay latest smooth)).toNat = timerNone := by
      rw [word_pending_projection]
      exact Nat.min_eq_right bound
    have unchanged : new = s.mem.read64 timer := by
      unfold new retainDeadline
      dsimp only
      rw [dead]
      have fits := (s.mem.read64 timer).isLt
      unfold timerNone
      rw [if_neg (by omega)]
    refine ⟨a, _, gate, aPC, aSP, aLive, aImage, ?_, ?_, ?_⟩
    · rw [if_pos over]
      exact aMem
    · rw [aMem, ← unchanged]
      exact correct
    · intro r h11 _
      exact aReg r h11
  · rw [if_neg over] at aPC
    have aTimer : value a 21#5 + 56 = timer := congrArg (fun x : Word => x + 56) (aReg 21#5 (by decide))
    have permitRead : a.mem.canRead (value a 21#5 + 56) 8 = true := by rw [aTimer, aMem]; exact readTimer
    have permitWrite : a.mem.canWrite (value a 21#5 + 56) 8 = true := by rw [aTimer, aMem]; exact writeTimer
    have fits : sent.toNat + delay.toNat < 2^64 := Nat.lt_of_not_ge over
    have noWrap : (sent + delay).toNat = sent.toNat + delay.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    have valueReady :
        (if (value a 11#5).toNat < (a.mem.read64 (value a 21#5 + 56)).toNat
          then value a 11#5 else a.mem.read64 (value a 21#5 + 56)) = new := by
      unfold new retainDeadline wordPending
      change delay = wordDelay latest smooth at delayReady
      rw [← delayReady, aSum, aTimer, aMem]
      have noUnder : ¬ (sent + delay).toNat < sent.toNat := by rw [noWrap]; omega
      simp only [if_neg noUnder]
    have patch : HasImage base (a.mem.write64 (value a 21#5 + 56)
        (if (value a 11#5).toNat < (a.mem.read64 (value a 21#5 + 56)).toNat
          then value a 11#5 else a.mem.read64 (value a 21#5 + 56))) := by
      rw [aTimer, aMem, aSum]
      exact stableImage base _ _ _ image separate
    obtain ⟨t, finish, loop, live, sp, memory, _, regs⟩ :=
      commit_pending_deadline base a aImage aLive aPC permitRead permitWrite patch
    change t.mem = a.mem.write64 (value a 21#5 + 56)
      (if (value a 11#5).toNat < (a.mem.read64 (value a 21#5 + 56)).toNat
        then value a 11#5 else a.mem.read64 (value a 21#5 + 56)) at memory
    have finalMem : t.mem = s.mem.write64 timer new := by rw [memory, valueReady, aTimer, aMem]
    have whole := fetchedAppend base s a t _ _ gate finish
    refine ⟨t, _, whole, loop, sp.trans aSP, live, ?_, ?_, ?_, ?_⟩
    · rw [finalMem]
      exact stableImage base _ _ _ image separate
    · rw [if_neg over]
      exact finalMem
    · rw [finalMem, word_roundtrip]
      exact correct
    · intro r h11 h12
      exact (regs r h12).trans (aReg r h11)

end Quic.DetectLoss.ARM64
