import Expected.QuicSetLossTimerX86_64AntiFinish
import Proofs.QuicSetLossTimerX86_64AntiGate
import Proofs.QuicSetLossTimerX86_64PeriodDeadline
import Proofs.QuicSetLossTimerX86_64Clock

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (nonvolatile)

set_option maxRecDepth 4096

theorem anti_finish_with_ambient :
  ∀ base s r w x,
    PeriodEntry base true {s with rip := periodAt base true 0} r w x →
    s.rip = base + 243 → canonical (base + 337) = true →
    canonical (statusAt base true 12) = true → canonical (statusAt base true 19) = true →
    canonical (clampAt base true 8) = true → canonical (clampAt base true 15) = true →
    apart (periodOriginAddress true s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 53 ∧
      t.rip = base + 337 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = antiDeadlineValue s ∧
      t.mem = (if antiEligible s then periodResultMemory base true s else s.mem) ∧
      memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨gateTrace, u, gateRun, gateBound, gatePC, live, regs, mem, preserved⟩ :=
    anti_gate_with_ambient base s admit.live pc admit.timerImage commit
  have dir : u.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) preserved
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
    obtain ⟨probeTrace, v, probeRun, probeBound, atEnd, vLive, vSP, value, kept, vMem, loaded, vAmbient⟩ :=
      period_deadline_with_ambient base true u r w x enter statusTarget ready addTarget doneTarget
        (by rwa [origin, frame])
    obtain ⟨t, commitRun, tPC, tLive, tMem, tRegs, tAmbient⟩ := anti_commit_with_ambient base v vLive atEnd loaded
    have conn : v.regs.rbx = u.regs.rbx := congrArg Prod.fst kept
    refine ⟨_, t, ((AllFetched.ofTimer gateRun).append probeRun).append (.ofTimer commitRun),
      ?_, tPC, tLive, ?_, ?_, ?_, tMem.trans (vMem.trans result), tMem ▸ loaded, tAmbient.trans (vAmbient.trans preserved)⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [tRegs, vSP, regs]
    · rw [tRegs, conn, regs]
    · rw [tRegs, value, origin, mem, word]
      exact (if_pos eligible).symm
  · rw [if_neg eligible] at gatePC ⊢
    refine ⟨gateTrace, u, .ofTimer gateRun, by omega, gatePC, live, ?_, ?_, ?_, mem, mem ▸ admit.timerImage, preserved⟩
    · rw [regs]
    · rw [regs]
    · rw [regs]
      exact (if_neg eligible).symm

theorem anti_finish_equal : AntiFinishExpected := by
  intro base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨trace, t, run, timing, loc, alive, sp, conn, value, mem, loaded, _⟩ :=
    anti_finish_with_ambient base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  exact ⟨trace, t, run, timing, loc, alive, sp, conn, value, mem, loaded⟩

end Quic.SetLossTimer.X86_64
