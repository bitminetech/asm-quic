import Expected.QuicSetLossTimerRFCX86_64DispatchSchedule
import Proofs.QuicSetLossTimerRFCX86_64ProbeScan
import Proofs.QuicSetLossTimerRFCX86_64AntiFinish
import Proofs.QuicSetLossTimerRFCX86_64LossGate
import Proofs.QuicSetLossTimerRFCX86_64Amplification
import Proofs.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address ambient)
open Quic.CloseTimer.X86_64 (subApart separateOffset)

set_option maxRecDepth 4096

theorem PeriodEntry.transport {base : Val} {anti : Bool} {s t : Cpu} {r w x : Val → Prop}
    (admit : PeriodEntry base anti s r w x) (active : t.ms = none) (pc : t.rip = periodAt base anti 0)
    (sp : t.regs.rsp = s.regs.rsp) (conn : t.regs.rbx = s.regs.rbx) (df : t.flags.df = s.flags.df)
    (img : memoryImage base t.mem = image)
    (pto : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) t.mem = Quic.PTOPeriodUncapped.X86_64.byteImage) :
    PeriodEntry base anti t r w x := {
  live := active
  pc := pc
  timerImage := img
  periodImage := pto
  timerFrame := by simpa only [periodFrame, sp] using admit.timerFrame
  periodFrameSeparate := by simpa only [periodFrame, sp] using admit.periodFrameSeparate
  connFrame := by simpa only [periodFrame, sp, conn] using admit.connFrame
  target := admit.target
  continuation := admit.continuation
  codeExtent := admit.codeExtent
  codeExecutable := admit.codeExecutable
  canonicalCode := admit.canonicalCode
  stackExtent := by simpa only [periodFrame, sp] using admit.stackExtent
  stackAligned := by simpa only [periodFrame, sp] using admit.stackAligned
  inputCanonical := by simpa only [sp] using admit.inputCanonical
  outputCanonical := by simpa only [sp] using admit.outputCanonical
  connExtent := by simpa only [conn] using admit.connExtent
  inputExtent := by simpa only [sp] using admit.inputExtent
  outputExtent := by simpa only [sp] using admit.outputExtent
  directionClear := by simpa only [df] using admit.directionClear
  inputReadable := by simpa only [sp] using admit.inputReadable
  stackReadable := by simpa only [periodFrame, sp] using admit.stackReadable
  outputWritable := by simpa only [sp] using admit.outputWritable
  connReadable := by simpa only [conn] using admit.connReadable }

theorem saved_clock_outside_scratch (s : Cpu) : apart (savedClockAddress s) 8 (periodFrame s) 24 := by
  have loc : periodFrame s + BitVec.ofNat 64 24 = savedClockAddress s := by
    unfold periodFrame savedClockAddress
    bv_omega
  rw [← loc]
  intro i hi j hj eq
  exact separateOffset (periodFrame s) (i := 0) (j := 24) (m := 24) (n := 8)
    (by decide) (by decide) j hj i hi (by simpa only [BitVec.add_zero] using eq.symm)

theorem probe_reset_equal : ProbeResetExpected := by
  intro base s live pc img
  let i : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  let t : Cpu := {s with
    rip := base + 166
    regs := {s.regs with rbp := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    oracle := s.undefBit.2.oracle}
  have executed : step i s = t := by
    simp [i, t, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Cpu.undefBit, BitVec.add_assoc]
  have decoded := fetchOffset base s 164 i (by decide) pc img (by decide)
  have ran : Fetched base s [observe i s] t := .next live decoded (executed.symm ▸ .done t)
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
  simpa [observe, Quic.PTOPeriod.X86_64.observe, i, pc] using ran

set_option maxHeartbeats 1000000 in
theorem dispatch_schedule_equal : DispatchScheduleExpected := by
  intro base s r w x e
  obtain ⟨g, gateRun, gPC, gLive, gRegs, gMem, gAmbient⟩ :=
    loss_gate_equal base s e.live e.pc e.timerImage e.commit
  have gateBound : (lossGateTrace base s).length ≤ 4 := by
    unfold lossGateTrace
    split <;> simp
  by_cases early : earlyCommit s
  · rw [if_pos early] at gPC
    have eq : dispatchSchedule base s = lossGateTrace base s := by simp [dispatchSchedule, early]
    refine ⟨g, eq.symm ▸ AllFetched.ofTimer gateRun, by rw [eq]; omega, gPC, gLive, ?_, ?_, ?_, gAmbient, ?_⟩
    · rw [gRegs]
    · rw [gRegs]
    · rw [gRegs, postLossDeadline, if_pos early]
    · intro a n outside i hi
      rw [gMem]
  · rw [if_neg early] at gPC
    obtain ⟨h, creditRun, hLive, hPC, hMem, hConn, hSP, hMin, _, hAmbient⟩ :=
      amplification_equal base g gLive gPC (gMem ▸ e.timerImage) e.creditFallthrough e.commit
    have sameCredit : creditBlocked g ↔ creditBlocked s := by
      simp only [creditBlocked, creditRead, creditSent, needsCredit, gMem, gRegs]
    have creditBound : (amplificationTrace base g).length ≤ 14 := by
      simp only [amplificationTrace, creditPrefixTrace, creditBodyTrace]
      repeat' first | split | simp only [List.length_append, List.length_cons, List.length_nil]
      all_goals omega
    have creditSchedule : amplificationTrace base g = amplificationTrace base s := by
      simp only [amplificationTrace, creditPrefixTrace, creditBodyTrace, needsCredit, gRegs, gMem]
    have hConn := hConn.trans (congrArg (·.rbx) gRegs)
    have hSP := hSP.trans (congrArg (·.rsp) gRegs)
    have hMin := hMin.trans (congrArg (·.r12) gRegs)
    have hMem := hMem.trans gMem
    have hAmbient := hAmbient.trans gAmbient
    have unsetMin : s.regs.r12 = unset := Classical.not_not.mp (fun yes => early (Or.inl yes))
    have ranPrefix := (AllFetched.ofTimer gateRun).append (AllFetched.ofTimer creditRun)
    by_cases blocked : creditBlocked s
    · simp only [sameCredit, if_pos blocked] at hPC
      have eq : dispatchSchedule base s = lossGateTrace base s ++ amplificationTrace base g := by
        simp [dispatchSchedule, early, blocked, creditSchedule]
      refine ⟨h, eq.symm ▸ ranPrefix, ?_, hPC, hLive, hSP, hConn, ?_, hAmbient, ?_⟩
      · rw [eq]
        simp only [List.length_append]
        omega
      · rw [hMin, unsetMin, postLossDeadline, if_neg early, if_pos blocked]
      · intro a n separate i fits
        rw [hMem]
    simp only [sameCredit, if_neg blocked] at hPC
    obtain ⟨u, resetRun, uPC, uLive, uMem, uRegs, uAmbient⟩ :=
      probe_reset_equal base h hLive hPC (hMem ▸ e.timerImage)
    have ranPrefix := ranPrefix.append (AllFetched.ofTimer resetRun)
    have uSP : u.regs.rsp = s.regs.rsp := by rw [uRegs]; exact hSP
    have uConn : u.regs.rbx = s.regs.rbx := by rw [uRegs]; exact hConn
    have uMem := uMem.trans hMem
    have uAmbient := uAmbient.trans hAmbient
    have uFrame : periodFrame u = periodFrame s := by rw [periodFrame, periodFrame, uSP]
    have uMin : u.regs.r12 = unset := by
      rw [uRegs]
      exact hMin.trans unsetMin
    have uIndex : u.regs.rbp = 0 := by rw [uRegs]
    have uImg : memoryImage base u.mem = image := uMem ▸ e.timerImage
    have uPtoImg : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) u.mem =
        Quic.PTOPeriodUncapped.X86_64.byteImage := uMem ▸ e.probePto.periodImage
    have uDF : u.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) uAmbient
    have uSpace (i : Fin 3) : probeSpace (atIndex u i) = probeSpace (atIndex s i) := by
      simp only [probeSpace, atIndex, uConn]
    have lookup : LookupEntry base true u :=
      ⟨uLive, uPC, uImg, uMem ▸ e.leafImage, by simpa only [periodFrame, uSP] using e.probePto.timerFrame,
        by simpa only [periodFrame, uSP] using e.leafFrame, by rw [uIndex]; change (0 : Val).toNat < 3; decide, e.spaceTarget, e.spaceReturn⟩
    have allFlight (i : Fin 3) :
        apart (probeSpace (atIndex u i) + spaceFlightOffset) 8 (periodFrame u) 24 := by
      rw [uSpace, uFrame]
      exact e.allFlight i
    have allSent (i : Fin 3) :
        apart (probeSpace (atIndex u i) + spaceSentOffset) 8 (periodFrame u) 24 := by
      rw [uSpace, uFrame]
      exact e.allSent i
    have probe : ProbeScanEntry base u r w x := {
      lookup := lookup
      pto := e.probePto.transport uLive rfl uSP uConn uDF uImg uPtoImg
      flightFrame := by simpa only [atIndex, probeSpace, uIndex] using allFlight 0
      sentFrame := by simpa only [atIndex, probeSpace, uIndex] using allSent 0
      flagsFrame := by rw [uConn, uFrame]; exact e.flagsFrame
      tryPto := e.tryPto
      skipPto := e.skipPto
      again := e.again
      statusTarget := e.statusTarget false
      ready := e.ready false
      addTarget := e.addTarget false
      doneTarget := e.doneTarget false
      firstIndex := uIndex
      initialMinimum := uMin
      allFlight := allFlight
      allSent := allSent }
    obtain ⟨v, scanRun, scanBound, vPC, vLive, vSP', vConn', _, vSpace, vMin, vAmbient', stable⟩ :=
      probe_scan_schedule_equal base u r w x probe
    have vSP := vSP'.trans uSP
    have vConn := vConn'.trans uConn
    have vAmbient := vAmbient'.trans uAmbient
    have vFrame : periodFrame v = periodFrame s := by rw [periodFrame, periodFrame, vSP]
    have vDF : v.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) vAmbient
    have frame (a : Val) (n : Nat) (separate : apart a n (periodFrame s) 24) :
        ∀ i, i < n → v.mem.read (address a i) = s.mem.read (address a i) := by
      simpa only [uMem, uFrame] using stable a n (uFrame.symm ▸ separate)
    have vImg : memoryImage base v.mem = image := by
      rw [← e.timerImage]
      unfold memoryImage
      apply List.map_congr_left
      intro i hi
      exact congrArg UInt8.ofBitVec (frame base image.length e.antiPto.timerFrame i (List.mem_range.mp hi))
    have vPtoImg : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) v.mem =
        Quic.PTOPeriodUncapped.X86_64.byteImage := by
      rw [← e.antiPto.periodImage]
      unfold Quic.PTOPeriodUncapped.X86_64.memoryImage
      apply List.map_congr_left
      intro i hi
      exact congrArg UInt8.ofBitVec (frame (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length
        e.antiPto.periodFrameSeparate i (List.mem_range.mp hi))
    have contribution (i : Fin 3) : probeContribution (atIndex u i) = probeContribution (atIndex s i) := by
      simp only [probeContribution, probeValue, probeEligible, atIndex, uMem, periodWords, callIndex,
        probeSpace, uConn]
    have chosen : probeMinimum u = probeMinimum s := by
      unfold probeMinimum
      rw [contribution 2, contribution 1, contribution 0]
    have scanSchedule : probeScanSchedule base u = probeScanSchedule base s := by
      have stepTrace (i : Fin 3) (m : Val) :
          probeIterationSchedule base (atMinimum u i m) = probeIterationSchedule base (atMinimum s i m) := by
        have pick : probeEligible (atMinimum u i m) ↔ probeEligible (atMinimum s i m) := by
          simp only [probeEligible, atMinimum, atIndex, uMem, uConn, probeSpace]
        have taken : decide (probeEligible (atMinimum u i m)) = decide (probeEligible (atMinimum s i m)) := by
          by_cases yes : probeEligible (atMinimum u i m)
          · simp [yes, pick.mp yes]
          · have no : ¬probeEligible (atMinimum s i m) := fun h => yes (pick.mpr h)
            simp [yes, no]
        unfold probeIterationSchedule probeValue
        rw [taken]
        simp only [periodWords, callIndex, atMinimum, atIndex, uMem, uSP, uConn, probeSpace]
      simp only [probeScanSchedule, contribution, stepTrace]
    have word (a : Val) (separate : apart a 8 (periodFrame s) 24) :
        v.mem.readSize .q a = s.mem.readSize .q a := by
      apply Mem.readN_congr
      exact frame a 8 separate
    have field (off : Nat) (bounded : off + 8 ≤ connectionSize) :
        v.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) =
          s.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) := by
      apply word
      simpa only [BitVec.add_zero] using subApart e.antiPto.connFrame (i := off) (j := 0)
        (m := 8) (n := 24) bounded (by decide)
    have origin : periodOriginAddress true v = periodOriginAddress true s := by
      simp only [periodOriginAddress, savedClockAddress, vSP]
      exact word _ (saved_clock_outside_scratch s)
    have vEntry : PeriodEntry base true {v with rip := periodAt base true 0} r w x :=
      e.antiPto.transport vLive rfl vSP vConn vDF vImg vPtoImg
    obtain ⟨t, antiRun, antiBound, tPC, tLive, tSP, tConn, tMin, tMem, _, tAmbient⟩ :=
      anti_finish_with_schedule base v r w x vEntry vPC e.commit (e.statusTarget true) (e.ready true)
        (e.addTarget true) (e.doneTarget true) (by rw [origin, vFrame]; exact e.clockFrame)
    have condition : canProbe v ↔ canProbe (withMin s (probeMinimum s)) := by
      unfold canProbe withMin
      have space : v.regs.r13 = probeSpace (atIndex s 2) := vSpace.trans (uSpace 2)
      have flags : v.mem.readSize .q (s.regs.rbx + (72 : Val)) = _ := word _ e.flagsFrame
      have flight : v.mem.readSize .q (probeSpace (atIndex s 2) + (488 : Val)) = _ := word _ (e.allFlight 2)
      rw [vMin, chosen, vConn, space, word _ e.roleFrame, flags, word _ e.ackFrame, flight]
    have words : periodWords v true = periodWords (withMin s (probeMinimum s)) true := by
      simp only [periodWords, callIndex, withMin, vConn]
      rw [show v.mem.readSize .q (s.regs.rbx + smoothOffset) = _ from field 0x8e0 (by decide),
        show v.mem.readSize .q (s.regs.rbx + varianceOffset) = _ from field 0x8e8 (by decide),
        show v.mem.readSize .q (s.regs.rbx + delayOffset) = _ from field 0x830 (by decide),
        show v.mem.readSize .q (s.regs.rbx + countOffset) = _ from field 0x8f8 (by decide)]
      rfl
    have vValue : antiDeadlineValue v = antiDeadlineValue (withMin s (probeMinimum s)) := by
      unfold antiDeadlineValue
      simp only [condition, origin, word _ e.clockFrame, words, vMin, chosen]
      rfl
    have antiScheduleEq : antiSchedule base v = antiSchedule base (withMin s (probeMinimum s)) := by
      have space : v.regs.r13 = probeSpace (atIndex s 2) := vSpace.trans (uSpace 2)
      have flags : v.mem.readSize .q (s.regs.rbx + (72 : Val)) = _ := word _ e.flagsFrame
      have flight : v.mem.readSize .q (probeSpace (atIndex s 2) + (488 : Val)) = _ := word _ (e.allFlight 2)
      have gate : antiEvents base v = antiEvents base (withMin s (probeMinimum s)) := by
        simp only [antiEvents, withMin, vMin, chosen, vConn, space, flags, flight, word _ e.roleFrame]
      unfold antiSchedule
      dsimp only
      rw [gate, origin, words, vSP, vConn, word _ e.clockFrame]
      by_cases yes : canProbe v
      · rw [if_pos yes, if_pos (condition.mp yes)]
        rfl
      · rw [if_neg yes, if_neg (fun h => yes (condition.mpr h))]
    have eq : dispatchSchedule base s =
        ((((lossGateTrace base s ++ amplificationTrace base g) ++ [(base + 164, none, none)]) ++
          probeScanSchedule base u) ++ antiSchedule base v) := by
      simp only [dispatchSchedule, if_neg early, if_neg blocked, creditSchedule, scanSchedule, antiScheduleEq,
        List.append_assoc]
    refine ⟨t, eq.symm ▸ (ranPrefix.append scanRun).append antiRun, ?_, tPC, tLive,
      tSP.trans vSP, tConn.trans vConn, ?_, tAmbient.trans vAmbient, ?_⟩
    · rw [eq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [tMin, vValue, postLossDeadline, if_neg early, if_neg blocked]
    · intro a n separate i hi
      rw [tMem]
      by_cases take : canProbe v
      · rw [if_pos take]
        exact (period_result_frame base true v a n (vFrame.symm ▸ separate) i hi).trans
          (frame a n separate i hi)
      · rw [if_neg take]
        exact frame a n separate i hi

theorem dispatch_equal : DispatchExpected := by
  intro base s r w x admit
  obtain ⟨t, run, rest⟩ := dispatch_schedule_equal base s r w x admit
  exact ⟨_, t, run, rest⟩

end Quic.SetLossTimer.RFC9002.X86_64
