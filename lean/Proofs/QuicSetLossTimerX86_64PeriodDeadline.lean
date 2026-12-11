import Expected.QuicSetLossTimerX86_64PeriodDeadline
import Proofs.QuicSetLossTimerX86_64PeriodResult
import Proofs.QuicSetLossTimerX86_64Clock
import Proofs.QuicSetLossTimerX86_64Deadline

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (nonvolatile)
open Quic.CloseTimer.X86_64 (subApart separateOffset stableWord)

set_option maxRecDepth 4096

theorem AllFetched.append {base : Val} {s u t : Cpu} {a b : List Event}
    (run : AllFetched base s a u) (tail : AllFetched base u b t) :
    AllFetched base s (a ++ b) t := by
  induction run with
  | done => exact tail
  | timer fetched _ ih => simpa only [List.append_assoc] using AllFetched.timer fetched (ih tail)
  | space fetched _ ih => simpa only [List.append_assoc] using AllFetched.space fetched (ih tail)
  | period fetched _ ih => simpa only [List.append_assoc] using AllFetched.period fetched (ih tail)

theorem AllFetched.ofTimer {base : Val} {s t : Cpu} {trace : List Event}
    (run : Fetched base s trace t) : AllFetched base s trace t := by
  simpa only [List.append_nil] using AllFetched.timer run (AllFetched.done t)

theorem period_result_stableWord (base : Val) (anti : Bool) (s : Cpu) (loc : Val)
    (separate : apart loc 8 (periodFrame s) 24) :
    (periodResultMemory base anti s).readSize .q loc = s.mem.readSize .q loc := by
  let f := periodFrame s
  have atInput : f + BitVec.ofNat 64 8 = s.regs.rsp := by unfold f periodFrame; bv_omega
  have atOutput : f + BitVec.ofNat 64 16 = s.regs.rsp + 8 := by unfold f periodFrame; bv_omega
  have slice (j : Nat) (bounded : j + 8 ≤ 24) : apart loc 8 (f + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart separate (i := 0) (j := j) (m := 8)
      (n := 8) (by decide) bounded
  have stack : apart loc 8 f 8 := by simpa only [BitVec.add_zero] using slice 0 (by decide)
  have input : apart loc 8 s.regs.rsp 8 := atInput ▸ slice 8 (by decide)
  have output : apart loc 8 (s.regs.rsp + 8) 8 := atOutput ▸ slice 16 (by decide)
  have prepared : (preparePeriod base anti s).readSize .q loc = s.mem.readSize .q loc :=
    (stableWord _ _ _ _ stack).trans (stableWord _ _ _ _ input)
  unfold periodResultMemory
  cases (Quic.PTOPeriod.result (periodWords s anti)).2
  · exact prepared
  · exact (stableWord _ _ _ _ output).trans prepared

private theorem clock_scratch (s : Cpu) : apart (savedClockAddress s) 8 (periodFrame s) 24 := by
  have loc : periodFrame s + BitVec.ofNat 64 24 = savedClockAddress s := by
    unfold periodFrame savedClockAddress
    bv_omega
  rw [← loc]
  intro i hi j hj eq
  exact separateOffset (periodFrame s) (i := 0) (j := 24) (m := 24) (n := 8)
    (by decide) (by decide) j hj i hi (by simpa only [BitVec.add_zero] using eq.symm)
theorem period_deadline_equal : PeriodDeadlineExpected := by
  intro base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨prefixTrace, u, prefixRun, prefixBound, atReady, uLive, uSP, uPeriod, uKept, uMem, uImg⟩ :=
    period_result_equal base anti s r w x admit statusTarget ready
  have prepare : ∃ trace v, Fetched base u trace v ∧ trace.length ≤ 1 ∧
      v.rip = base + BitVec.ofNat 64 (addOffset anti) ∧ v.ms = none ∧
      v.regs.rsp = s.regs.rsp ∧ v.regs.rax = u.regs.rax ∧ nonvolatile v = nonvolatile s ∧
      originAddress anti v = periodOriginAddress anti s ∧ v.mem = u.mem := by
    cases anti
    · have r13 : u.regs.r13 = s.regs.r13 := congrArg (·.2.2.2.1) uKept
      have origin : originAddress false u = periodOriginAddress false s := by
        simp only [originAddress, periodOriginAddress, Bool.false_eq_true, if_false, r13]
      exact ⟨[], u, .done u, by decide, atReady, uLive, uSP, rfl, uKept, origin, rfl⟩
    · obtain ⟨v, run, pc, alive, mem, regs⟩ := clock_load_equal base u uLive atReady uImg
      have clock : u.mem.readSize .q (u.regs.rsp + 16) = s.mem.readSize .q (savedClockAddress s) := by
        rw [uSP, uMem]
        exact period_result_stableWord base true s (savedClockAddress s) (clock_scratch s)
      refine ⟨_, v, run, Nat.le_refl 1, pc, alive, ?_, ?_, ?_, ?_, mem⟩
      · rw [regs]
        exact uSP
      · rw [regs]
      · unfold nonvolatile at *
        rw [regs]
        exact uKept
      · simpa [originAddress, periodOriginAddress, regs] using clock
  obtain ⟨readyTrace, v, readyRun, readyBound, vPC, vLive, vSP, vPeriod, vKept, vOrigin, vMem⟩ := prepare
  have vImg : memoryImage base v.mem = image := vMem ▸ uImg
  obtain ⟨tailTrace, t, tailRun, tailBound, tPC, tLive, tRegs, tMem⟩ :=
    deadline_equal base anti v vLive vPC vImg addTarget doneTarget
  refine ⟨_, t, (prefixRun.append (.ofTimer readyRun)).append (.ofTimer tailRun),
    ?_, tPC, tLive, ?_, ?_, ?_, tMem.trans (vMem.trans uMem), tMem ▸ vImg⟩
  · simp only [List.length_append]
    omega
  · rw [tRegs]
    exact vSP
  · rw [tRegs, vOrigin, vPeriod, uPeriod, vMem, uMem]
    rw [period_result_stableWord base anti s _ originFrame]
  · unfold nonvolatile at *
    rw [tRegs]
    exact vKept

end Quic.SetLossTimer.X86_64
