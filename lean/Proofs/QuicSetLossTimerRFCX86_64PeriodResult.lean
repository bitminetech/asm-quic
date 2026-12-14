import Expected.QuicSetLossTimerRFCX86_64PeriodSchedule
import Expected.QuicSetLossTimerRFCX86_64PeriodResult
import Proofs.QuicSetLossTimerRFCX86_64PeriodReturn
import Proofs.QuicSetLossTimerRFCX86_64PeriodStatus

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (nonvolatile)
open Quic.CloseTimer.X86_64 (foldRead subApart read_write_word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem period_result_image (base : Val) (anti : Bool) (s : Cpu)
    (loaded : memoryImage base s.mem = image)
    (separate : apart base image.length (periodFrame s) 24) :
    memoryImage base (periodResultMemory base anti s) = image := by
  let f := periodFrame s
  have atInput : f + BitVec.ofNat 64 8 = s.regs.rsp := by unfold f periodFrame; bv_omega
  have atOutput : f + BitVec.ofNat 64 16 = s.regs.rsp + 8 := by unfold f periodFrame; bv_omega
  have slice (j : Nat) (bounded : j + 8 ≤ 24) : apart base image.length (f + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart separate (i := 0) (j := j) (m := image.length)
      (n := 8) (by omega) bounded
  have stack : apart base image.length f 8 := by simpa only [BitVec.add_zero] using slice 0 (by decide)
  have input : apart base image.length s.regs.rsp 8 := atInput ▸ slice 8 (by decide)
  have output : apart base image.length (s.regs.rsp + 8) 8 := atOutput ▸ slice 16 (by decide)
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  let stores := [(s.regs.rsp, callIndex anti s), (f, periodContinuation base anti)]
  have prefixApart : ∀ slot ∈ stores, apart base image.length slot.1 8 := by
    intro slot member
    simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact input
    · exact stack
  have fallback := foldRead stores base image.length s.mem prefixApart i (List.mem_range.mp hi)
  have success (v : Val) := foldRead (stores ++ [(s.regs.rsp + 8, v)])
    base image.length s.mem (by
      intro slot member
      rcases List.mem_append.mp member with left | right
      · exact prefixApart slot left
      · have eq := List.mem_singleton.mp right
        subst slot
        exact output) i (List.mem_range.mp hi)
  unfold periodResultMemory
  cases (Quic.PTOPeriodUncapped.result (periodWords s anti)).2 with
  | some v => exact success v
  | none => exact fallback

theorem period_result_with_ambient :
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 40 ∧
      t.rip = statusAt base anti 19 ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = (Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset ∧
      Quic.PTOPeriod.X86_64.nonvolatile t = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      t.mem = periodResultMemory base anti s ∧ memoryImage base t.mem = image ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s ∧
      trace = callSchedule base anti s.regs.rsp ++ ptoSchedule base anti s ++
        statusSchedule base anti s.regs.rsp (Quic.PTOPeriodUncapped.result (periodWords s anti)).1 := by
  intro base anti s r w x admit statusTarget periodReady
  obtain ⟨callTrace, leafTrace, u, v, callRun, periodRun, nCall, nPeriod, returnPC, returnSP,
    returnLive, code, kept, ambient, mem, callScheduleEq, leafScheduleEq, _⟩ := period_return_with_schedule base anti s r w x admit
  have resultMem : v.mem = periodResultMemory base anti s := mem
  have img : memoryImage base v.mem = image := by
    rw [resultMem]
    exact period_result_image base anti s admit.timerImage admit.timerFrame
  have answer : returnedPeriod v = (Quic.PTOPeriodUncapped.result (periodWords s anti)).2.getD unset := by
    unfold returnedPeriod
    rw [code, returnSP, resultMem]
    unfold periodResultMemory
    let inp := periodWords s anti
    let us := Quic.PTOPeriodUncapped.duration inp.space inp.smooth inp.variance inp.delay inp.count
    have resultEq : Quic.PTOPeriodUncapped.result inp =
        (if inp.space.toNat ≤ 2 ∧ us < 2 ^ 64 then (0, some (BitVec.ofNat 64 us)) else (2, none)) := rfl
    change (if (Quic.PTOPeriodUncapped.result inp).1 = 0#64 then
      (match (Quic.PTOPeriodUncapped.result inp).2 with
       | some v => (preparePeriod base anti s).writeSize .q (s.regs.rsp + 8) v
       | none => preparePeriod base anti s).readSize .q (s.regs.rsp + 8)
      else unset) = (Quic.PTOPeriodUncapped.result inp).2.getD unset
    rw [resultEq]
    split
    · simp only [Option.getD_some]
      exact read_write_word _ _ _
    · change (if 2#64 = 0#64 then (preparePeriod base anti s).readSize .q (s.regs.rsp + 8) else unset) = unset
      rw [if_neg (by decide : 2#64 ≠ 0#64)]
  obtain ⟨readyTrace, t, readyRun, bound, readyPC, readyLive, readyRegs, readyMem, readyAmbient, readySchedule⟩ :=
    period_status_with_ambient base anti v returnLive returnPC img statusTarget periodReady
  refine ⟨callTrace ++ leafTrace ++ readyTrace, t, ?_, ?_, readyPC, readyLive, ?_, ?_, ?_, ?_, ?_, readyAmbient.trans ambient, ?_⟩
  · rw [List.append_assoc]
    have tail : AllFetched base v readyTrace t := by
      simpa using AllFetched.timer readyRun (AllFetched.done t)
    exact .timer callRun (.period periodRun tail)
  · simp only [List.length_append, nCall]
    have nReady : readyTrace.length ≤ 4 := by rw [bound]; split <;> decide
    omega
  · rw [readyRegs]
    exact returnSP
  · rw [readyRegs]
    exact answer
  · unfold nonvolatile at kept ⊢
    rw [readyRegs]
    exact kept
  · exact readyMem.trans resultMem
  · rw [readyMem]
    exact img

  · rw [callScheduleEq, leafScheduleEq, readySchedule, returnSP, code]

theorem period_result_equal : PeriodResultExpected := by
  intro base anti s r w x admit statusTarget ready
  obtain ⟨trace, t, run, timing, pc, live, sp, value, kept, mem, loaded, _, _⟩ :=
    period_result_with_ambient base anti s r w x admit statusTarget ready
  exact ⟨trace, t, run, timing, pc, live, sp, value, kept, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
