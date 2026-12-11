import Expected.QuicSetLossTimerX86_64ProbeIteration
import Proofs.QuicSetLossTimerX86_64LossIteration
import Proofs.QuicSetLossTimerX86_64ProbeGate
import Proofs.QuicSetLossTimerX86_64ProbeAdvance
import Proofs.QuicSetLossTimerX86_64PeriodDeadline

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address nonvolatile ambient)
open Quic.CloseTimer.X86_64 (subApart read_write_word)

set_option maxRecDepth 4096

theorem probe_iteration_frame (base : Val) (s : Cpu) (region : Val) (width : Nat)
    (frame : apart region width (periodFrame s) 24) :
    ∀ i, i < width → (probeIterationMemory base s).read (address region i) = s.mem.read (address region i) := by
  intro i hi
  unfold probeIterationMemory
  by_cases take : probeEligible s
  · rw [if_pos take]
    exact (period_result_frame base false {s with mem := lookupMemory base true s} region width frame i hi).trans
      (lookupMemory_frame base true s region width frame i hi)
  · rw [if_neg take]
    exact lookupMemory_frame base true s region width frame i hi

theorem probe_iteration_equal : ProbeIterationExpected := by
  intro base s r w x e
  obtain ⟨timerTrace, leafTrace, called, u, timerRun, leafRun, startBound, uPC, uSP, uLive, _, uKept,
    uWritten, uAmbient⟩ := lookup_return_with_ambient base true s e.lookup
  have uMem : u.mem = lookupMemory base true s := uWritten
  have uConn : u.regs.rbx = s.regs.rbx := congrArg (·.1) uKept
  have uIndex : u.regs.rbp = s.regs.rbp := congrArg (·.2.1) uKept
  have uMin : u.regs.r12 = s.regs.r12 := congrArg (·.2.2.1) uKept
  have uImg : memoryImage base u.mem = image := by
    rw [uMem, ← e.lookup.timerImage]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec
      (lookupMemory_frame base true s base image.length e.lookup.timerFrame i (List.mem_range.mp hi))
  have unchanged (loc : Val) (separate : apart loc 8 (periodFrame s) 24) :
      u.mem.readSize .q loc = s.mem.readSize .q loc := by
    rw [uMem]
    apply Mem.readN_congr
    exact lookupMemory_frame base true s loc 8 separate
  have stableField (off : Nat) (bounded : off+8 ≤ connectionSize) :
      u.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) := by
    apply unchanged
    simpa only [BitVec.add_zero] using subApart e.pto.connFrame (i := off) (j := 0)
      (m := 8) (n := 24) bounded (by decide)
  have selected : spaceAddress u = probeSpace s := by
    have offset : u.mem.readSize .q (u.regs.rsp + 8) = Quic.Space.Registered.result s.regs.rbp := by
      rw [uWritten, uSP]
      exact read_write_word _ _ _
    unfold spaceAddress probeSpace
    rw [uConn, offset]
  have qualification : eligible u ↔ probeEligible s := by
    unfold eligible probeEligible
    rw [selected, uConn, uIndex, unchanged _ e.flagsFrame, unchanged _ e.flightFrame]
  obtain ⟨gateTrace, v, gateRun, gateBound, vPC, vLive, vRegs, vMem, vAmbient⟩ :=
    probe_gate_with_ambient base u uLive uPC uImg e.tryPto e.skipPto
  have vSP : v.regs.rsp = s.regs.rsp := by rw [vRegs, uSP]
  have vConn : v.regs.rbx = s.regs.rbx := by rw [vRegs, uConn]
  have vIndex : v.regs.rbp = s.regs.rbp := by rw [vRegs, uIndex]
  have vMin : v.regs.r12 = s.regs.r12 := by rw [vRegs, uMin]
  have vSpace : v.regs.r13 = probeSpace s := by rw [vRegs, selected]
  have vImg : memoryImage base v.mem = image := vMem ▸ uImg
  have prefixRun : AllFetched base s (timerTrace ++ (leafTrace ++ gateTrace)) v :=
    .timer timerRun (.space leafRun (.ofTimer gateRun))
  let picked := decide (probeEligible s)
  have pick : (picked = true) = probeEligible s := by
    exact decide_eq_true_eq
  have vPC' : v.rip = base + (if probeEligible s then 160 else 230) := by
    simpa only [qualification] using vPC
  have stage : ∃ trace z, AllFetched base v trace z ∧ trace.length ≤ 46 ∧
      z.rip = base + (if picked then 222 else 230) ∧ z.ms = none ∧
      z.regs.rsp = s.regs.rsp ∧ z.regs.rbx = s.regs.rbx ∧ z.regs.rbp = s.regs.rbp ∧
      z.regs.r12 = s.regs.r12 ∧ (probeEligible s → z.regs.rax = probeValue s) ∧
      z.mem = probeIterationMemory base s ∧ memoryImage base z.mem = image ∧ ambient z = ambient s := by
    by_cases eligible : probeEligible s
    · rw [if_pos eligible] at vPC'
      have ptoImg : Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) v.mem =
          Quic.PTOPeriod.X86_64.byteImage := by
        rw [vMem, uMem, ← e.pto.periodImage]
        unfold Quic.PTOPeriod.X86_64.memoryImage
        apply List.map_congr_left
        intro i hi
        exact congrArg UInt8.ofBitVec (lookupMemory_frame base true s (ptoBase base)
          Quic.PTOPeriod.X86_64.byteImage.length e.pto.periodFrameSeparate i (List.mem_range.mp hi))
      have dir : v.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) (vAmbient.trans uAmbient)
      have entry : PeriodEntry base false v r w x := {
        live := vLive
        pc := vPC'
        timerImage := vImg
        periodImage := ptoImg
        timerFrame := by simpa only [periodFrame, vSP] using e.pto.timerFrame
        periodFrameSeparate := by simpa only [periodFrame, vSP] using e.pto.periodFrameSeparate
        connFrame := by simpa only [periodFrame, vConn, vSP] using e.pto.connFrame
        target := e.pto.target
        continuation := e.pto.continuation
        codeExtent := e.pto.codeExtent
        codeExecutable := e.pto.codeExecutable
        canonicalCode := e.pto.canonicalCode
        stackExtent := by simpa only [periodFrame, vSP] using e.pto.stackExtent
        stackAligned := by simpa only [periodFrame, vSP] using e.pto.stackAligned
        inputCanonical := by simpa only [vSP] using e.pto.inputCanonical
        outputCanonical := by simpa only [vSP] using e.pto.outputCanonical
        connExtent := by simpa only [vConn] using e.pto.connExtent
        inputExtent := by simpa only [vSP] using e.pto.inputExtent
        outputExtent := by simpa only [vSP] using e.pto.outputExtent
        directionClear := by simpa only [dir] using e.pto.directionClear
        inputReadable := by simpa only [vSP] using e.pto.inputReadable
        stackReadable := by simpa only [periodFrame, vSP] using e.pto.stackReadable
        outputWritable := by simpa only [vSP] using e.pto.outputWritable
        connReadable := by simpa only [vConn] using e.pto.connReadable }
      have origin : periodOriginAddress false v = probeSpace s + spaceSentOffset := by
        simp only [periodOriginAddress, Bool.false_eq_true, if_false, vSpace]
      have frame : periodFrame v = periodFrame s := by simp only [periodFrame, vSP]
      have words : periodWords v false = periodWords s false := by
        unfold periodWords callIndex
        simp only [Bool.false_eq_true, if_false, vIndex, vMem, vConn]
        rw [show u.mem.readSize .q (s.regs.rbx + smoothOffset) = _ from stableField 0x8e0 (by decide),
          show u.mem.readSize .q (s.regs.rbx + varianceOffset) = _ from stableField 0x8e8 (by decide),
          show u.mem.readSize .q (s.regs.rbx + delayOffset) = _ from stableField 0x830 (by decide),
          show u.mem.readSize .q (s.regs.rbx + countOffset) = _ from stableField 0x8f8 (by decide)]
        rfl
      have memV : periodResultMemory base false v = probeIterationMemory base s := by
        unfold probeIterationMemory
        rw [if_pos eligible]
        simp only [periodResultMemory, periodWords, preparePeriod, callIndex, periodFrame,
          Bool.false_eq_true, if_false, vIndex, vSP, vConn, vMem, uMem]
      obtain ⟨trace, z, run, bound, pc, live, sp, value, kept, m, img, ambientZ⟩ :=
        period_deadline_with_ambient base false v r w x entry e.statusTarget e.ready e.addTarget e.doneTarget
          (by rw [frame, origin]; exact e.sentFrame)
      have timingPC : z.rip = base + (if picked then 222 else 230) := by
        rw [if_pos (pick.mpr eligible)]
        exact pc
      refine ⟨trace, z, run, bound, timingPC, live, sp.trans vSP, ?_, ?_, ?_, ?_, m.trans memV,
        img, ambientZ.trans (vAmbient.trans uAmbient)⟩
      · exact (congrArg (·.1) kept).trans vConn
      · exact (congrArg (·.2.1) kept).trans vIndex
      · exact (congrArg (·.2.2.1) kept).trans vMin
      · intro _
        rw [value, words, origin, vMem, unchanged _ e.sentFrame]
        rfl
    · have timingPC : v.rip = base + (if picked then 222 else 230) := by
        rw [if_neg (fun h => eligible (pick.mp h))]
        rw [if_neg eligible] at vPC'
        exact vPC'
      refine ⟨[], v, .done v, by decide, timingPC, vLive, vSP, vConn, vIndex, vMin, ?_, ?_, vImg,
        vAmbient.trans uAmbient⟩
      · exact fun no => False.elim (eligible no)
      · unfold probeIterationMemory
        rw [if_neg eligible]
        exact vMem.trans uMem
  obtain ⟨periodTrace, z, periodRun, periodBound, zPC, zLive, zSP, zConn, zIndex, zMin, zValue,
    zMem, zImg, zAmbient⟩ := stage
  obtain ⟨advanceTrace, t, advanceRun, advanceBound, tPC, tLive, tRegs, tMem, tAmbient⟩ :=
    probe_advance_with_ambient base picked z zLive zPC zImg e.skipPto e.again
  refine ⟨_, t, (prefixRun.append periodRun).append (.ofTimer advanceRun), ?_, ?_, tLive,
    ?_, ?_, ?_, ?_, tMem.trans zMem, tAmbient.trans zAmbient⟩
  · simp only [List.length_append]
    omega
  · rwa [zIndex] at tPC
  · rw [tRegs]
    exact zSP
  · rw [tRegs]
    exact zConn
  · rw [tRegs, zIndex]
  · rw [tRegs]
    change (if picked = true then earlier z.regs.rax z.regs.r12 else z.regs.r12) = _
    simp only [pick, zMin]
    by_cases yes : probeEligible s
    · rw [if_pos yes, if_pos yes, zValue yes]
    · rw [if_neg yes, if_neg yes]

end Quic.SetLossTimer.X86_64
