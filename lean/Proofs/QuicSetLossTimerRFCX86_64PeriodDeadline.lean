import Expected.QuicSetLossTimerRFCX86_64ProbeSchedule
import Proofs.QuicSetLossTimerRFCX86_64PeriodReturn
import Expected.QuicSetLossTimerRFCX86_64PeriodDeadline
import Proofs.QuicSetLossTimerRFCX86_64PeriodResult
import Proofs.QuicSetLossTimerRFCX86_64Clock
import Proofs.QuicSetLossTimerRFCX86_64Deadline

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (address nonvolatile)
open Quic.CloseTimer.X86_64 (subApart separateOffset foldRead)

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

theorem period_result_frame (base : Val) (anti : Bool) (s : Cpu) (loc : Val) (width : Nat)
    (separate : apart loc width (periodFrame s) 24) :
    ∀ i, i < width → (periodResultMemory base anti s).read (address loc i) = s.mem.read (address loc i) := by
  let f := periodFrame s
  have atInput : f + BitVec.ofNat 64 8 = s.regs.rsp := by unfold f periodFrame; bv_omega
  have atOutput : f + BitVec.ofNat 64 16 = s.regs.rsp + 8 := by unfold f periodFrame; bv_omega
  have slice (j : Nat) (bounded : j + 8 ≤ 24) : apart loc width (f + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart separate (i := 0) (j := j) (m := width)
      (n := 8) (by omega) bounded
  have stack : apart loc width f 8 := by simpa only [BitVec.add_zero] using slice 0 (by decide)
  have input : apart loc width s.regs.rsp 8 := atInput ▸ slice 8 (by decide)
  have output : apart loc width (s.regs.rsp + 8) 8 := atOutput ▸ slice 16 (by decide)
  let stores := [(s.regs.rsp, callIndex anti s), (f, periodContinuation base anti)]
  have storesApart : ∀ slot ∈ stores, apart loc width slot.1 8 := by
    intro slot member
    simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact input
    · exact stack
  have fallback := foldRead stores loc width s.mem storesApart
  have success (v : Val) := foldRead (stores ++ [(s.regs.rsp + 8, v)]) loc width s.mem (by
    intro slot member
    rcases List.mem_append.mp member with left | right
    · exact storesApart slot left
    · have eq := List.mem_singleton.mp right
      subst slot
      exact output)
  unfold periodResultMemory
  cases (Quic.PTOPeriodUncapped.result (periodWords s anti)).2 with
  | some v => exact success v
  | none => exact fallback

theorem period_result_stableWord (base : Val) (anti : Bool) (s : Cpu) (loc : Val)
    (separate : apart loc 8 (periodFrame s) 24) :
    (periodResultMemory base anti s).readSize .q loc = s.mem.readSize .q loc := by
  apply Mem.readN_congr
  exact period_result_frame base anti s loc 8 separate

private theorem clock_scratch (s : Cpu) : apart (savedClockAddress s) 8 (periodFrame s) 24 := by
  have loc : periodFrame s + BitVec.ofNat 64 24 = savedClockAddress s := by
    unfold periodFrame savedClockAddress
    bv_omega
  rw [← loc]
  intro i hi j hj eq
  exact separateOffset (periodFrame s) (i := 0) (j := 24) (m := 24) (n := 8)
    (by decide) (by decide) j hj i hi (by simpa only [BitVec.add_zero] using eq.symm)
theorem period_deadline_with_schedule :
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    apart (periodOriginAddress anti s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 46 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = deadline (s.mem.readSize .q (periodOriginAddress anti s))
        ((Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset).toNat ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s ∧
      trace = periodDeadlineSchedule base anti s := by
  intro base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨prefixTrace, u, prefixRun, prefixBound, atReady, uLive, uSP, uPeriod, uKept, uMem, uImg, uAmbient, prefixSchedule⟩ :=
    period_result_with_ambient base anti s r w x admit statusTarget ready
  have prepare : ∃ trace v, Fetched base u trace v ∧ trace.length ≤ 1 ∧
      v.rip = base + BitVec.ofNat 64 (addOffset anti) ∧ v.ms = none ∧
      v.regs.rsp = s.regs.rsp ∧ v.regs.rax = u.regs.rax ∧ nonvolatile v = nonvolatile s ∧
      originAddress anti v = periodOriginAddress anti s ∧ v.mem = u.mem ∧
      Quic.PTOPeriod.X86_64.ambient v = Quic.PTOPeriod.X86_64.ambient u ∧
      trace = (if anti then [(base + 396, some (savedClockAddress s, 8), none)] else []) := by
    cases anti
    · have r13 : u.regs.r13 = s.regs.r13 := congrArg (·.2.2.2.1) uKept
      have origin : originAddress false u = periodOriginAddress false s := by
        simp only [originAddress, periodOriginAddress, Bool.false_eq_true, if_false, r13]
      exact ⟨[], u, .done u, by decide, atReady, uLive, uSP, rfl, uKept, origin, rfl, rfl, rfl⟩
    · obtain ⟨v, run, pc, alive, mem, regs, ambient⟩ := clock_load_with_ambient base u uLive atReady uImg
      have clock : u.mem.readSize .q (u.regs.rsp + 16) = s.mem.readSize .q (savedClockAddress s) := by
        rw [uSP, uMem]
        exact period_result_stableWord base true s (savedClockAddress s) (clock_scratch s)
      refine ⟨_, v, run, Nat.le_refl 1, pc, alive, ?_, ?_, ?_, ?_, mem, ambient, ?_⟩
      · rw [regs]
        exact uSP
      · rw [regs]
      · unfold nonvolatile at *
        rw [regs]
        exact uKept
      · simpa [originAddress, periodOriginAddress, regs] using clock
      · simp only [savedClockAddress, uSP, if_true]
  obtain ⟨readyTrace, v, readyRun, readyBound, vPC, vLive, vSP, vPeriod, vKept, vOrigin, vMem, vAmbient, readySchedule⟩ := prepare
  have vImg : memoryImage base v.mem = image := vMem ▸ uImg
  obtain ⟨tailTrace, t, tailRun, tailBound, tPC, tLive, tRegs, tMem, tAmbient, tailSchedule⟩ :=
    deadline_with_ambient base anti v vLive vPC vImg addTarget doneTarget
  refine ⟨_, t, (prefixRun.append (.ofTimer readyRun)).append (.ofTimer tailRun),
    ?_, tPC, tLive, ?_, ?_, ?_, tMem.trans (vMem.trans uMem), tMem ▸ vImg, tAmbient.trans (vAmbient.trans uAmbient), ?_⟩
  · simp only [List.length_append]
    omega
  · rw [tRegs]
    exact vSP
  · rw [tRegs, vOrigin, vPeriod, uPeriod, vMem, uMem]
    rw [period_result_stableWord base anti s _ originFrame]
  · unfold nonvolatile at *
    rw [tRegs]
    exact vKept

  · rw [prefixSchedule, readySchedule, tailSchedule, vOrigin, vPeriod, uPeriod, vMem, uMem,
        period_result_stableWord base anti s _ originFrame]
    rfl

theorem period_deadline_schedule_equal : PeriodDeadlineScheduleExpected := by
  intro base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨trace, t, run, timing, pc, live, sp, value, kept, mem, loaded, effects, schedule⟩ :=
    period_deadline_with_schedule base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  exact ⟨t, schedule ▸ run, schedule ▸ timing, pc, live, sp, value, kept, mem, loaded, effects⟩

theorem public_period_schedule (base : Val) (anti : Bool) (s : Cpu) (r w x : Val → Prop)
    (admit : PeriodEntry base anti s r w x) :
    periodDeadlineSchedule base anti s =
      publicPeriodSchedule base anti s.regs.rsp s.regs.rbx (periodOriginAddress anti s)
        (s.mem.readSize .q (periodOriginAddress anti s)) (periodWords s anti) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, leaf⟩ :=
    period_return_with_schedule base anti s r w x admit
  unfold periodDeadlineSchedule publicPeriodSchedule
  rw [leaf]
  rfl

theorem period_deadline_with_ambient :
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    apart (periodOriginAddress anti s) 8 (periodFrame s) 24 →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 46 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = deadline (s.mem.readSize .q (periodOriginAddress anti s))
        ((Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset).toNat ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨t, run, timing, pc, live, sp, value, kept, mem, loaded, effects⟩ :=
    period_deadline_schedule_equal base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  exact ⟨_, t, run, timing, pc, live, sp, value, kept, mem, loaded, effects⟩

theorem period_deadline_equal : PeriodDeadlineExpected := by
  intro base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  obtain ⟨trace, t, run, timing, pc, live, sp, value, kept, mem, loaded, _⟩ :=
    period_deadline_with_ambient base anti s r w x admit statusTarget ready addTarget doneTarget originFrame
  exact ⟨trace, t, run, timing, pc, live, sp, value, kept, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
