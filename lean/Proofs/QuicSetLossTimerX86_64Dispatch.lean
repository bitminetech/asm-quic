import Expected.QuicSetLossTimerX86_64Dispatch
import Proofs.QuicSetLossTimerX86_64ProbeScan
import Proofs.QuicSetLossTimerX86_64AntiFinish
import Proofs.QuicSetLossTimerX86_64LossGate

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address ambient)
open Quic.CloseTimer.X86_64 (subApart separateOffset)

set_option maxRecDepth 4096

theorem PeriodEntry.transport {base : Val} {anti : Bool} {s t : Cpu} {r w x : Val → Prop}
    (admit : PeriodEntry base anti s r w x) (active : t.ms = none) (pc : t.rip = periodAt base anti 0)
    (sp : t.regs.rsp = s.regs.rsp) (conn : t.regs.rbx = s.regs.rbx) (df : t.flags.df = s.flags.df)
    (img : memoryImage base t.mem = image)
    (pto : Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) t.mem = Quic.PTOPeriod.X86_64.byteImage) :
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

theorem dispatch_equal : DispatchExpected := by
  intro base s r w x e
  obtain ⟨gateTrace, u, gateRun, gateSteps, uPC, uLive, uRegs, uMem, uAmbient⟩ :=
    loss_gate_with_ambient base s e.live e.pc e.timerImage e.commit
  have gateBound : gateTrace.length ≤ 5 := by
    rw [gateSteps]
    split <;> (try split) <;> decide
  by_cases early : earlyCommit s
  · rw [if_pos early] at uPC uRegs
    refine ⟨gateTrace, u, .ofTimer gateRun, by omega, uPC, uLive, ?_, ?_, ?_, uAmbient, ?_⟩
    · rw [uRegs]
    · rw [uRegs]
    · rw [uRegs, postLossDeadline, if_pos early]
    · intro a n outside i hi
      rw [uMem]
  · rw [if_neg early] at uPC uRegs
    have uSP : u.regs.rsp = s.regs.rsp := by rw [uRegs]
    have uConn : u.regs.rbx = s.regs.rbx := by rw [uRegs]
    have uFrame : periodFrame u = periodFrame s := by rw [periodFrame, periodFrame, uSP]
    have uMin : u.regs.r12 = unset := by
      rw [uRegs]
      exact Classical.not_not.mp (fun yes => early (Or.inl yes))
    have uIndex : u.regs.rbp = 0 := by rw [uRegs]
    have uImg : memoryImage base u.mem = image := uMem ▸ e.timerImage
    have uPtoImg : Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) u.mem =
        Quic.PTOPeriod.X86_64.byteImage := uMem ▸ e.probePto.periodImage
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
    obtain ⟨scanTrace, v, scanRun, scanBound, vPC, vLive, vSP', vConn', _, vMin, vAmbient', stable⟩ :=
      probe_scan_equal base u r w x probe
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
    have vPtoImg : Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) v.mem =
        Quic.PTOPeriod.X86_64.byteImage := by
      rw [← e.antiPto.periodImage]
      unfold Quic.PTOPeriod.X86_64.memoryImage
      apply List.map_congr_left
      intro i hi
      exact congrArg UInt8.ofBitVec (frame (ptoBase base) Quic.PTOPeriod.X86_64.byteImage.length
        e.antiPto.periodFrameSeparate i (List.mem_range.mp hi))
    have chosen : probeMinimum u = probeMinimum s := by
      unfold probeMinimum
      have contribution (i : Fin 3) : probeContribution (atIndex u i) = probeContribution (atIndex s i) := by
        simp only [probeContribution, probeValue, probeEligible, atIndex, uMem, periodWords, callIndex,
          probeSpace, uRegs]
      rw [contribution 2, contribution 1, contribution 0]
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
    obtain ⟨antiTrace, t, antiRun, antiBound, tPC, tLive, tSP, tConn, tMin, tMem, _, tAmbient⟩ :=
      anti_finish_with_ambient base v r w x vEntry vPC e.commit (e.statusTarget true) (e.ready true)
        (e.addTarget true) (e.doneTarget true) (by rw [origin, vFrame]; exact e.clockFrame)
    have vValue : antiDeadlineValue v = antiDeadlineValue (withMin s (probeMinimum s)) := by
      have condition : antiEligible v ↔ antiEligible (withMin s (probeMinimum s)) := by
        unfold antiEligible withMin
        rw [vMin, chosen, vConn, word _ e.roleFrame, word _ e.flagsFrame]
      have words : periodWords v true = periodWords (withMin s (probeMinimum s)) true := by
        simp only [periodWords, callIndex, withMin, vConn]
        rw [show v.mem.readSize .q (s.regs.rbx + smoothOffset) = _ from field 0x8e0 (by decide),
          show v.mem.readSize .q (s.regs.rbx + varianceOffset) = _ from field 0x8e8 (by decide),
          show v.mem.readSize .q (s.regs.rbx + delayOffset) = _ from field 0x830 (by decide),
          show v.mem.readSize .q (s.regs.rbx + countOffset) = _ from field 0x8f8 (by decide)]
        rfl
      unfold antiDeadlineValue
      simp only [condition, origin, word _ e.clockFrame, words, vMin, chosen]
      rfl
    refine ⟨_, t, ((AllFetched.ofTimer gateRun).append scanRun).append antiRun, ?_, tPC, tLive,
      tSP.trans vSP, tConn.trans vConn, ?_, tAmbient.trans vAmbient, ?_⟩
    · simp only [List.length_append]
      omega
    · rw [tMin, vValue, postLossDeadline, if_neg early]
    · intro a n separate i hi
      rw [tMem]
      by_cases take : antiEligible v
      · rw [if_pos take]
        exact (period_result_frame base true v a n (vFrame.symm ▸ separate) i hi).trans
          (frame a n separate i hi)
      · rw [if_neg take]
        exact frame a n separate i hi

end Quic.SetLossTimer.X86_64
