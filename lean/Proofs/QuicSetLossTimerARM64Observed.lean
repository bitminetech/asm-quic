import Expected.QuicSetLossTimerARM64Observed
import Proofs.QuicSetLossTimerARM64Access
import Proofs.QuicSetLossTimerARM64Bytes

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod (apart connectionSize)
open Quic.PTOPeriod.ARM64 (ptr)
open Quic.CloseTimer.ARM64 (apartSymm subApart word_roundtrip)

theorem timer_observed_equal : TimerObservedExpected := by
  intro base s entry lease
  let timer := ptr s 0 + lossTimerOffset
  let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
  obtain ⟨m, t, ran, steps, scratch, committed, pc, stack, running, status, x19, x20, x21,
    x22, x29, x30⟩ := timer_schedule_equal base s entry
  have result : t.mem = m.write64 timer (reference r).2 := committed
  have allSlots : InsideFrame s (lossWrites s) :=
    addInside s _ 2 (addInside s _ 1 (firstInside s))
  have uncommitted (a : Word) (stack : outsideBytes (frame s) a 80) : m.cells a = s.mem.cells a :=
    (scratchBytes scratch stack).trans (writtenBytes s (lossWrites s) allSlots stack)
  have untouched (a : Word) (stack : outsideBytes (frame s) a 80) (write : outsideBytes timer a 8) :
      t.mem.cells a = s.mem.cells a := by
    rw [result, write64_outside _ _ _ _ write]
    exact uncommitted a stack
  refine ⟨m, t, ran, ?_, ?_, result, ?_, pc, stack, running, status, x19, x20, x21, x22, x29,
    x30, uncommitted, untouched, ?_, ?_, ?_⟩
  · simp only [List.length_append, show (commitTail base s).length = 6 from rfl]
    omega
  · intro event member
    obtain ⟨bounded, rights⟩ := timer_access_equal base s event member
    exact ⟨bounded, rights lease⟩
  · rw [result]
    exact word_roundtrip _ _ _
  · intro i hi
    apply uncommitted
    have sep := subApart entry.connectionSeparate (i := 2304) (j := 0)
      (m := 8) (n := 80) (by decide) (by decide)
    have timerStack : apart timer 8 (frame s) 80 := by simpa only [BitVec.add_zero] using sep
    exact timerStack i hi
  · intro i hi
    apply untouched
    · exact entry.clockSeparate i hi
    · have sep := subApart (apartSymm lease.buffers.separate) (i := 0) (j := 2304) (m := 8) (n := 8)
        (by decide) (by decide)
      have clockTimer : apart (ptr s 1) 8 timer 8 := by
        simpa only [BitVec.add_zero] using sep
      exact clockTimer i hi

  · exact timer_public_trace base s

end Quic.SetLossTimer.ARM64
