import Expected.QuicSetLossTimerRFCX86_64DispatchSchedule
import Proofs.QuicSetLossTimerRFCX86_64AntiGate
import Proofs.QuicSetLossTimerRFCX86_64PeriodDeadline
import Proofs.QuicSetLossTimerRFCX86_64Clock

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (nonvolatile)

set_option maxRecDepth 4096

theorem anti_finish_with_schedule :
  ∀ base s r w x,
    PeriodEntry base true {s with rip := periodAt base true 0} r w x →
    s.rip = base + 308 → canonical (base + 422) = true →
    canonical (statusAt base true 12) = true → canonical (statusAt base true 19) = true →
    canonical (clampAt base true 8) = true → canonical (clampAt base true 15) = true →
    apart (periodOriginAddress true s) 8 (periodFrame s) 24 →
    ∃ t, AllFetched base s (antiSchedule base s) t ∧ (antiSchedule base s).length ≤ 57 ∧
      t.rip = base + 422 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = antiDeadlineValue s ∧
      t.mem = (if canProbe s then periodResultMemory base true s else s.mem) ∧
      memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨u, gateRun, gatePC, live, regs, mem, preserved⟩ :=
    anti_gate_equal base s admit.live pc admit.timerImage commit
  have gateBound : (antiEvents base s).length ≤ 10 := by
    simp only [antiEvents]
    repeat' first | split | simp only [List.length_cons, List.length_nil, List.length_append]
    all_goals omega
  have dir : u.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) preserved
  by_cases eligible : canProbe s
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
    obtain ⟨probeTrace, v, probeRun, probeBound, atEnd, vLive, vSP, value, kept, vMem, loaded, vAmbient, schedule⟩ :=
      period_deadline_with_schedule base true u r w x enter statusTarget ready addTarget doneTarget
        (by rwa [origin, frame])
    obtain ⟨t, commitRun, tPC, tLive, tMem, tRegs, tAmbient⟩ := anti_commit_with_ambient base v vLive atEnd loaded
    have conn : v.regs.rbx = u.regs.rbx := congrArg Prod.fst kept
    have eq : antiSchedule base s = antiEvents base s ++ probeTrace ++ [(base + 419, none, none)] := by
      unfold antiSchedule
      dsimp only
      rw [if_pos eligible, schedule, public_period_schedule base true u r w x enter, origin, regs, mem, word,
        List.append_assoc]
    refine ⟨t, eq.symm ▸ ((AllFetched.ofTimer gateRun).append probeRun).append (.ofTimer commitRun),
      ?_, tPC, tLive, ?_, ?_, ?_, tMem.trans (vMem.trans result), tMem ▸ loaded, tAmbient.trans (vAmbient.trans preserved)⟩
    · rw [eq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [tRegs, vSP, regs]
    · rw [tRegs, conn, regs]
    · rw [tRegs, value, origin, mem, word]
      exact (if_pos eligible).symm
  · rw [if_neg eligible] at gatePC ⊢
    have eq : antiSchedule base s = antiEvents base s := by simp [antiSchedule, eligible]
    refine ⟨u, eq.symm ▸ AllFetched.ofTimer gateRun, by rw [eq]; omega, gatePC, live, ?_, ?_, ?_, mem, mem ▸ admit.timerImage, preserved⟩
    · rw [regs]
    · rw [regs]
    · rw [regs]
      exact (if_neg eligible).symm

theorem anti_finish_equal : AntiFinishExpected := by
  intro base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨t, run, timing, loc, alive, sp, conn, value, mem, loaded, _⟩ :=
    anti_finish_with_schedule base s r w x admit pc commit statusTarget ready addTarget doneTarget originFrame
  exact ⟨_, t, run, timing, loc, alive, sp, conn, value, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
