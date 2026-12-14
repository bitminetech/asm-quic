import Proofs.QuicSetLossTimerRFCX86_64Schedule

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.CloseTimer.X86_64 (read_write_word)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem dispatchClock (s : Cpu) : periodOriginAddress true (dispatchView s) = s.regs.rsi := by
  change (entrySpills s).readSize .q (s.regs.rsp - 56 + 16) = _
  exact read_write_word _ _ _

theorem dispatchRead {s : Cpu} (e : ExecutionEntry base s r w x)
    (p : Val) (h : p ∈ s.regs.rsi :: readSlots s.regs.rdi) :
    (dispatchView s).mem.readSize .q p = s.mem.readSize .q p := by
  apply Mem.readN_congr
  apply prologueFrame
  rcases List.mem_cons.mp h with rfl | member
  · exact e.clockFrame
  · exact frameSlots s e.connFrame p member

theorem publicTrace {base : Val} {s t : Cpu}
    (a : ExecutionEntry base s r w x) (b : ExecutionEntry base t r' w' x')
    (sp : s.regs.rsp = t.regs.rsp) (conn : s.regs.rdi = t.regs.rdi)
    (clock : s.regs.rsi = t.regs.rsi)
    (same : ∀ p ∈ s.regs.rsi :: readSlots s.regs.rdi, s.mem.readSize .q p = t.mem.readSize .q p) :
    timerSchedule base s = timerSchedule base t := by
  have loss (i : Val) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
      s.mem.readSize .q (lossSlot s.regs.rdi i) = t.mem.readSize .q (lossSlot t.regs.rdi i) := by
    rw [← conn]
    apply same
    rcases hi with rfl | rfl | rfl
    · change s.regs.rdi + 344#64 + 56#64 ∈ _
      simp [BitVec.add_assoc, readSlotsForm]
    · change s.regs.rdi + 840#64 + 56#64 ∈ _
      simp [BitVec.add_assoc, readSlotsForm]
    · change s.regs.rdi + 1336#64 + 56#64 ∈ _
      simp [BitVec.add_assoc, readSlotsForm]
  have eq0 := loss 0 (by simp)
  have eq1 := loss 1 (by simp)
  have eq2 := loss 2 (by simp)
  have minEq : initialLoss s = initialLoss t := by
    have both {i j k l : Val} (h : i = j) (g : k = l) : earlier i k = earlier j l := by rw [h,g]
    exact both eq2 (both eq1 eq0)
  have dispatch : dispatchSchedule base (dispatchView s) = dispatchSchedule base (dispatchView t) := by
    refine dispatch_schedule_congr (congrArg (fun v : Val => v - 56) sp) conn minEq ?_
    intro p h
    rw [dispatchClock] at h
    rcases List.mem_cons.mp h with rfl | member
    · have ptr : savedClockAddress (dispatchView s) = savedClockAddress (dispatchView t) :=
        congrArg (fun v : Val => v - 56 + 16) sp
      have left : (dispatchView s).mem.readSize .q (savedClockAddress (dispatchView s)) = s.regs.rsi :=
        dispatchClock s
      rw [left, ptr, clock]
      exact (dispatchClock t).symm
    · change p ∈ s.regs.rsi :: readSlots s.regs.rdi at member
      have other := member
      rw [clock,conn] at other
      exact (dispatchRead a p member).trans ((same p member).trans (dispatchRead b p other).symm)
  have before : entrySchedule base s = entrySchedule base t := by
    unfold entrySchedule
    dsimp only
    rw [eq0,eq1,eq2,sp,conn]
  simp only [timerSchedule, bodySchedule, before, dispatch, terminalTrace, sp, conn]

end Quic.SetLossTimer.RFC9002.X86_64
