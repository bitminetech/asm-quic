import Expected.QuicSetLossTimerRFCX86_64ProbeSchedule
import Expected.QuicSetLossTimerRFCX86_64PeriodReturn
import Proofs.QuicPTOPeriodUncappedX86_64Equal
import Proofs.QuicSetLossTimerRFCX86_64PeriodCall

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address nonvolatile ambient)
open Quic.CloseTimer.X86_64 (foldRead subApart separateOffset stableWord read_write_word)

set_option maxRecDepth 4096

theorem period_return_with_schedule :
  ∀ base anti s r w x, PeriodEntry base anti s r w x →
    let result := Quic.PTOPeriodUncapped.result (periodWords s anti)
    ∃ (callTrace leafTrace : List Quic.PTOPeriod.Event) (u t : Cpu),
      Fetched base s callTrace u ∧
      Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) u leafTrace t ∧
      callTrace.length = 6 ∧ leafTrace.length ≤ 30 ∧
      t.rip = periodContinuation base anti ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧
      t.regs.rax = result.1 ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s ∧
      t.mem = (match result.2 with
        | some v => (preparePeriod base anti s).writeSize .q (s.regs.rsp + 8) v
        | none => preparePeriod base anti s) ∧
      callTrace = callSchedule base anti s.regs.rsp ∧ leafTrace = ptoSchedule base anti s ∧
      ptoSchedule base anti s = publicPtoSchedule (ptoBase base) { (default : Cpu) with
        regs := { (default : Regs) with rdi := s.regs.rbx, rsi := s.regs.rsp, rdx := s.regs.rsp + 8, rsp := s.regs.rsp - 8 } } (periodWords s anti) := by
  intro base anti s r w x admit
  let p := ptoBase base
  let f := periodFrame s
  let cap := periodContinuation base anti
  have inputAt : f + BitVec.ofNat 64 8 = s.regs.rsp := by unfold f periodFrame; bv_omega
  have outputAt : f + BitVec.ofNat 64 16 = s.regs.rsp + 8 := by unfold f periodFrame; bv_omega
  have slice (region : Val) (width j : Nat) (bounded : j+8 ≤ 24) (h : apart region width f 24) :
      apart region width (f + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := j) (m := width) (n := 8) (by omega) bounded
  have timer16 : apart base image.length f 16 := by
    simpa only [BitVec.add_zero] using subApart admit.timerFrame (i := 0) (j := 0)
      (m := image.length) (n := 16) (by omega) (by decide)
  have leafStack : apart p Quic.PTOPeriodUncapped.X86_64.byteImage.length f 8 := by
    simpa only [BitVec.add_zero] using slice p _ 0 (by decide) admit.periodFrameSeparate
  have leafInput : apart p Quic.PTOPeriodUncapped.X86_64.byteImage.length s.regs.rsp 8 := by
    rw [← inputAt]
    exact slice p _ 8 (by decide) admit.periodFrameSeparate
  have leafOutput : apart p Quic.PTOPeriodUncapped.X86_64.byteImage.length (s.regs.rsp + 8) 8 := by
    rw [← outputAt]
    exact slice p _ 16 (by decide) admit.periodFrameSeparate
  have stackInput : apart s.regs.rsp 8 f 8 := by
    intro i hi j hj
    exact fun eq => separateOffset f (i := 0) (j := 8) (m := 8) (n := 8) (by decide) (by decide) j hj i hi
      (by simpa only [BitVec.add_zero, inputAt] using eq.symm)
  have stackOutput : apart f 8 (s.regs.rsp + 8) 8 := by
    rw [← outputAt]
    simpa only [BitVec.add_zero] using separateOffset f (i := 0) (j := 16) (m := 8) (n := 8) (by decide) (by decide)
  have inputOutput : apart s.regs.rsp 8 (s.regs.rsp + 8) 8 := by
    rw [← outputAt, ← inputAt]
    exact separateOffset f (i := 8) (j := 16) (m := 8) (n := 8) (by decide) (by decide)
  obtain ⟨trace, u, run, obs, ip, live, regs, mem, _, uAmbient⟩ :=
    period_call_with_ambient base anti s admit.live admit.pc admit.timerImage timer16 admit.target
  have prepared : u.mem = preparePeriod base anti s := mem
  have leafImg : Quic.PTOPeriodUncapped.X86_64.memoryImage p u.mem = Quic.PTOPeriodUncapped.X86_64.byteImage := by
    rw [← admit.periodImage]
    unfold Quic.PTOPeriodUncapped.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    rw [mem]
    refine foldRead [(s.regs.rsp, callIndex anti s), (f, cap)] p Quic.PTOPeriodUncapped.X86_64.byteImage.length s.mem ?_
      i (List.mem_range.mp hi)
    intro slot member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact leafInput
    · exact leafStack
  have returnWord : u.mem.readSize .q u.regs.rsp = cap := by
    rw [mem, regs]
    exact read_write_word _ _ _
  have df : u.flags.df = false :=
    (congrArg (·.2.2.2.2.2) uAmbient).trans admit.directionClear
  have leafEntry : Quic.PTOPeriodUncapped.X86_64.Entry p u r w x := {
    image := leafImg
    live := live
    ip := ip
    codeExtent := admit.codeExtent
    codeExecutable := admit.codeExecutable
    canonicalCode := admit.canonicalCode
    canonicalSpace := by rw [regs]; exact admit.inputCanonical
    canonicalReturn := by rw [returnWord]; exact admit.continuation
    connExtent := by rw [regs]; exact admit.connExtent
    spaceExtent := by rw [regs]; exact admit.inputExtent
    outputExtent := by rw [regs]; exact admit.outputExtent
    stackExtent := by rw [regs]; exact admit.stackExtent
    stackAligned := by rw [regs]; exact admit.stackAligned
    directionClear := df
    spaceReadable := by rw [regs]; exact admit.inputReadable
    stackReadable := by rw [regs]; exact admit.stackReadable
    outputWritable := by rw [regs]; exact admit.outputWritable
    connSpace := by rw [regs, ← inputAt]; exact slice _ _ 8 (by decide) admit.connFrame
    connOutput := by rw [regs, ← outputAt]; exact slice _ _ 16 (by decide) admit.connFrame
    spaceOutput := by rw [regs]; exact inputOutput
    stackOutput := by rw [regs]; exact stackOutput
    codeOutput := by rw [regs]; exact leafOutput }
  have io : Quic.PTOPeriodUncapped.X86_64.PeriodIO u r := by
    unfold Quic.PTOPeriodUncapped.X86_64.PeriodIO
    rw [regs]
    exact ⟨admit.connReadable, admit.outputCanonical⟩
  have indexWord : u.mem.readSize .q u.regs.rsi = callIndex anti s := by
    rw [mem, regs]
    exact (stableWord _ _ _ _ stackInput).trans (read_write_word _ _ _)
  have field (off : Nat) (bounded : off + 8 ≤ connectionSize) :
      u.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) := by
    have h : apart (s.regs.rbx + BitVec.ofNat 64 off) 8 f 24 := by
      simpa only [BitVec.add_zero] using subApart admit.connFrame (i := off) (j := 0)
        (m := 8) (n := 24) bounded (by decide)
    rw [mem]
    have a := slice _ _ 0 (by decide) h
    have b := slice _ _ 8 (by decide) h
    rw [inputAt] at b
    have a' : apart (s.regs.rbx + BitVec.ofNat 64 off) 8 f 8 := by
      simpa only [BitVec.add_zero] using a
    exact (stableWord _ _ _ _ a').trans (stableWord _ _ _ _ b)
  have inputs : Quic.PTOPeriodUncapped.X86_64.inputs u = periodWords s anti := by
    unfold Quic.PTOPeriodUncapped.X86_64.inputs Quic.PTOPeriodUncapped.readInputs Quic.PTOPeriodUncapped.X86_64.arguments periodWords
    rw [indexWord]
    simp only [regs]
    rw [show u.mem.readSize .q (s.regs.rbx + Quic.PTOPeriodUncapped.smoothOffset) = _ from field 0x8e0 (by decide),
      show u.mem.readSize .q (s.regs.rbx + Quic.PTOPeriodUncapped.varianceOffset) = _ from field 0x8e8 (by decide),
      show u.mem.readSize .q (s.regs.rbx + Quic.PTOPeriodUncapped.delayOffset) = _ from field 0x830 (by decide),
      show u.mem.readSize .q (s.regs.rbx + Quic.PTOPeriodUncapped.countOffset) = _ from field 0x8f8 (by decide)]
    rfl
  obtain ⟨t, fetched, output, normal, bound⟩ := Quic.PTOPeriodUncapped.X86_64.equal p u r w x leafEntry io
  obtain ⟨status, rsp, rip, alive, kept, effects⟩ := normal
  have exactTrace : Quic.PTOPeriodUncapped.X86_64.fullTrace p u = ptoSchedule base anti s := by
    unfold ptoSchedule Quic.PTOPeriodUncapped.X86_64.fullTrace
    simp only [Quic.PTOPeriodUncapped.X86_64.inputs,
      Quic.PTOPeriodUncapped.X86_64.remainingTrace, Quic.PTOPeriodUncapped.X86_64.invalidTrace,
      Quic.PTOPeriodUncapped.X86_64.varianceTrace, Quic.PTOPeriodUncapped.X86_64.frontTrace,
      Quic.PTOPeriodUncapped.X86_64.smoothTrace, Quic.PTOPeriodUncapped.X86_64.smoothSum,
      Quic.PTOPeriodUncapped.X86_64.delayedSum, Quic.PTOPeriodUncapped.X86_64.delayTrace,
      Quic.PTOPeriodUncapped.X86_64.delayedRoute, Quic.PTOPeriodUncapped.X86_64.countTrace,
      Quic.PTOPeriodUncapped.X86_64.outputPeriod, Quic.PTOPeriodUncapped.X86_64.successTail,
      Quic.PTOPeriodUncapped.X86_64.failureTail, Quic.PTOPeriodUncapped.X86_64.arguments, periodFrame, regs, prepared]
    rfl
  refine ⟨trace, Quic.PTOPeriodUncapped.X86_64.fullTrace p u, u, t, run, fetched, ?_, bound, ?_, ?_,
    alive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [obs]
    rfl
  · rw [rip, returnWord]
  · rw [rsp, regs]
    exact inputAt
  · rw [status, inputs]
  · change Quic.PTOPeriodUncapped.X86_64.nonvolatile t = nonvolatile s
    rw [kept]
    unfold Quic.PTOPeriodUncapped.X86_64.nonvolatile nonvolatile
    rw [regs]
  · exact effects.trans uAmbient
  · rw [output]
    unfold Quic.PTOPeriodUncapped.X86_64.referenceMemory
    rw [inputs, prepared, regs]
    rfl

  · exact obs
  · exact exactTrace
  · rw [← exactTrace]
    simp only [Quic.PTOPeriodUncapped.X86_64.fullTrace, publicPtoSchedule,
      Quic.PTOPeriodUncapped.X86_64.remainingTrace,
      Quic.PTOPeriodUncapped.X86_64.invalidTrace, Quic.PTOPeriodUncapped.X86_64.varianceTrace,
      Quic.PTOPeriodUncapped.X86_64.frontTrace, Quic.PTOPeriodUncapped.X86_64.smoothTrace,
      Quic.PTOPeriodUncapped.X86_64.smoothSum, Quic.PTOPeriodUncapped.X86_64.delayedSum,
      Quic.PTOPeriodUncapped.X86_64.delayTrace, Quic.PTOPeriodUncapped.X86_64.delayedRoute,
      Quic.PTOPeriodUncapped.X86_64.countTrace, Quic.PTOPeriodUncapped.X86_64.outputPeriod,
      Quic.PTOPeriodUncapped.X86_64.successTail, Quic.PTOPeriodUncapped.X86_64.failureTail, inputs, regs]
    rfl

theorem period_return_equal : PeriodReturnExpected := by
  intro base anti s r w x admit
  obtain ⟨a, b, u, t, f, g, n, m, pc, sp, live, status, kept, effects, mem, _, _, _⟩ :=
    period_return_with_schedule base anti s r w x admit
  exact ⟨a, b, u, t, f, g, n, m, pc, sp, live, status, kept, effects, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
