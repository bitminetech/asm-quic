import Expected.QuicSetLossTimerRFCARM64Bytes
import Proofs.QuicSetLossTimerRFCARM64Execution
import Proofs.QuicSetLossTimerARM64Bytes
import Proofs.QuicSetLossTimerRFCARM64LossScan

namespace Quic.SetLossTimer.RFC9002.ARM64

set_option maxRecDepth 8000

open Arm64
open Quic.PTOPeriod.ARM64 (ptr)
open Quic.CloseTimer.ARM64 (apartSymm subApart word_roundtrip)

open Quic.SetLossTimer.ARM64 (write64_outside)

private theorem outsideSlot {a sp : Word} (outside : outsideBytes sp a 80)
    {offset : Nat} (fits : offset + 8 ≤ 80) :
    outsideBytes (sp + BitVec.ofNat 64 offset) a 8 := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact outside _ (by omega)

theorem scratchBytes {a sp : Word} {m n : Memory} (h : ProbeScratch sp m n)
    (outside : outsideBytes sp a 80) : n.cells a = m.cells a := by
  induction h with
  | same => rfl
  | index _ _ ih =>
    exact (write64_outside _ _ _ _ (outsideSlot outside (offset := 48) (by decide))).trans ih
  | result _ _ ih =>
    exact (write64_outside _ _ _ _ (outsideSlot outside (offset := 56) (by decide))).trans ih

theorem writtenBytes (s : State) (words : List (Word × Word))
    (inside : InsideFrame s words) {a : Word} (outside : outsideBytes (frame s) a 80) :
    (applyStackWords s words).cells a = s.mem.cells a := by
  unfold applyStackWords
  suffices h : ∀ m : Memory, (words.foldl (fun m (p,v) => m.write64 p v) m).cells a =
      m.cells a from h s.mem
  induction words with
  | nil => intro m; rfl
  | cons head tail ih =>
    intro m
    obtain ⟨j, fits, slot⟩ := inside head (by simp)
    rw [List.foldl_cons, ih (fun w member => inside w (by simp [member]))]
    exact write64_outside _ _ _ _ (slot ▸ outsideSlot outside fits)

theorem timer_bytes_equal : TimerBytesExpected := by
  intro base s entry lease
  let timer := ptr s 0 + lossTimerOffset
  let r := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
  obtain ⟨trace, m, t, ran, scratch, result, pc, stack, running, status, x19, x20, x21,
    x22, x29, x30⟩ := timer_execution_equal base s entry
  have result' : t.mem = m.write64 timer (choose r) := result
  have allSlots : InsideFrame s (lossWrites s) :=
    addInside s _ 2 (addInside s _ 1 (firstInside s))
  have untouched (a : Word) (stack : outsideBytes (frame s) a 80) (write : outsideBytes timer a 8) :
      t.mem.cells a = s.mem.cells a := by
    have initial : m.cells a = s.mem.cells a :=
      (scratchBytes scratch stack).trans (writtenBytes s (lossWrites s) allSlots stack)
    exact (congrArg (fun m : Memory => m.cells a) result').trans
      ((write64_outside m timer a (choose r) write).trans initial)
  refine ⟨trace, t, ran, ?_, pc, stack, running, status, x19, x20, x21, x22, x29, x30,
    untouched, ?_⟩
  · rw [result']
    exact word_roundtrip m timer (choose r)
  · intro i hi
    apply untouched
    · exact entry.clockSeparate i hi
    · have sep := subApart (apartSymm lease.separate) (i := 0) (j := 2304) (m := 8) (n := 8)
        (by decide) (by decide)
      have clockTimer : Quic.PTOPeriod.apart (ptr s 1) 8 timer 8 := by
        simpa only [BitVec.add_zero] using sep
      exact clockTimer i hi

end Quic.SetLossTimer.RFC9002.ARM64
