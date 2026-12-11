import Expected.QuicSetLossTimerX86_64AntiFinish
import Proofs.QuicSetLossTimerX86_64AntiGate
import Proofs.QuicSetLossTimerX86_64PeriodDeadline
import Proofs.QuicSetLossTimerX86_64Clock

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod.X86_64 (nonvolatile)

set_option maxRecDepth 4096

theorem anti_finish_equal : AntiFinishExpected := by
  intro base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨gateTrace, u, gateRun, gateBound, gatePC, live, regs, mem, dir⟩ :=
    anti_gate_with_direction base s admit.live pc admit.timerImage commit
  by_cases eligible : antiEligible s
  · rw [if_pos eligible] at gatePC ⊢
    have enter : PeriodEntry base true u r w x := {
      live := live
      pc := gatePC
      timerImage := by simpa only [regs, mem, dir, periodFrame] using admit.timerImage
      periodImage := by simpa only [regs, mem, dir, periodFrame] using admit.periodImage
      timerFrame := by simpa only [regs, mem, dir, periodFrame] using admit.timerFrame
      periodFrameSeparate := by simpa only [regs, mem, dir, periodFrame] using admit.periodFrameSeparate
      connFrame := by simpa only [regs, mem, dir, periodFrame] using admit.connFrame
      target := admit.target
      continuation := admit.continuation
      codeExtent := admit.codeExtent
      codeExecutable := admit.codeExecutable
      canonicalCode := admit.canonicalCode
      stackExtent := by simpa only [regs, mem, dir, periodFrame] using admit.stackExtent
      stackAligned := by simpa only [regs, mem, dir, periodFrame] using admit.stackAligned
      inputCanonical := by simpa only [regs, mem, dir, periodFrame] using admit.inputCanonical
      outputCanonical := by simpa only [regs, mem, dir, periodFrame] using admit.outputCanonical
      connExtent := by simpa only [regs, mem, dir, periodFrame] using admit.connExtent
      inputExtent := by simpa only [regs, mem, dir, periodFrame] using admit.inputExtent
      outputExtent := by simpa only [regs, mem, dir, periodFrame] using admit.outputExtent
      directionClear := by simpa only [regs, mem, dir, periodFrame] using admit.directionClear
      inputReadable := by simpa only [regs, mem, dir, periodFrame] using admit.inputReadable
      stackReadable := by simpa only [regs, mem, dir, periodFrame] using admit.stackReadable
      outputWritable := by simpa only [regs, mem, dir, periodFrame] using admit.outputWritable
      connReadable := by simpa only [regs, mem, dir, periodFrame] using admit.connReadable }
    have origin : periodOriginAddress true u = periodOriginAddress true s := by
      simp only [periodOriginAddress, savedClockAddress, mem, regs]
    have word : periodWords u true = periodWords s true := by
      simp only [periodWords, callIndex, mem, regs]
    have frame : periodFrame u = periodFrame s := by rw [periodFrame, periodFrame, regs]
    have result : periodResultMemory base true u = periodResultMemory base true s := by
      simp only [periodResultMemory, preparePeriod, callIndex, word, regs, mem, frame]
    obtain ⟨probeTrace, v, probeRun, probeBound, atEnd, vLive, vSP, value, kept, vMem, loaded⟩ :=
      period_deadline_equal base true u r w x enter statusTarget ready addTarget doneTarget
        (by rwa [origin, frame])
    obtain ⟨t, commitRun, tPC, tLive, tMem, tRegs⟩ := anti_commit_equal base v vLive atEnd loaded
    have conn : v.regs.rbx = u.regs.rbx := congrArg Prod.fst kept
    refine ⟨_, t, ((AllFetched.ofTimer gateRun).append probeRun).append (.ofTimer commitRun),
      ?_, tPC, tLive, ?_, ?_, ?_, tMem.trans (vMem.trans result), tMem ▸ loaded⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [tRegs, vSP, regs]
    · rw [tRegs, conn, regs]
    · rw [tRegs, value, origin, mem, word]
      exact (if_pos eligible).symm
  · rw [if_neg eligible] at gatePC ⊢
    refine ⟨gateTrace, u, .ofTimer gateRun, by omega, gatePC, live, ?_, ?_, ?_, mem, mem ▸ admit.timerImage⟩
    · rw [regs]
    · rw [regs]
    · rw [regs]
      exact (if_neg eligible).symm

end Quic.SetLossTimer.X86_64
