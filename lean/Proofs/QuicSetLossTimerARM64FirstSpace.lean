import Expected.QuicSetLossTimerARM64LossSchedule
import Proofs.QuicSetLossTimerARM64Prefix
import Proofs.QuicSetLossTimerARM64Space

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (apartSymm frameImage frameRead statePerm subApart word_roundtrip)

set_option maxRecDepth 3000

private theorem subSlot {b : Word} {n : Nat} (s : State) (h : apart b n (frame s) 80)
    (j : Nat) (hj : j + 8 ≤ 80) : apart b n (frame s + BitVec.ofNat 64 j) 8 := by
  simpa only [BitVec.add_zero] using subApart h (i := 0) (j := j) (m := n) (n := 8) (by omega) hj

private theorem stackImage (base : Word) (s : State) (e : FirstSpaceEntry base s) :
    Quic.Space.ARM64.HasImage (spaceBase base)
      ((prefixStores s).foldl (fun m (a, v) => m.write64 a v) s.mem) := by
  apply frameImage _ _ e.calleeImage
  have separation : apart (spaceBase base) (4 * Quic.Space.ARM64.words.length) (frame s) 80 :=
    e.calleeSeparate
  intro a member
  simp only [prefixStores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using subSlot s separation 0 (by decide)
  · exact subSlot s separation 8 (by decide)
  · exact subSlot s separation 16 (by decide)
  · exact subSlot s separation 24 (by decide)
  · exact subSlot s separation 32 (by decide)
  · exact subSlot s separation 40 (by decide)
  · exact subSlot s separation 64 (by decide)
  · exact subSlot s separation 48 (by decide)

theorem first_space_pointers_equal : FirstSpacePointersExpected := by
  intro base s e
  obtain ⟨start, fetched, atSpace, running, stack, lr, conn, slotIn, slotOut, ix, earliest, mem⟩ :=
    prefix_equal base s e.toPrefixEntry
  have input : Quic.Space.ARM64.input start = 0 := by
    change start.mem.read64 (ptr start 0) = 0
    rw [mem, slotIn]
    exact word_roundtrip _ _ _
  have core : SpaceCoreEntry (spaceBase base) start := by
    refine ⟨running, ?_, atSpace, ?_, ?_, ?_, ?_⟩
    · rw [mem]
      exact stackImage base s e
    · rw [input]
      change (0 : Word).toNat < 3
      decide
    · rw [mem, slotIn]
      exact frameRead _ _ _ _ e.slotRead
    · rw [mem, slotOut, statePerm]
      exact e.frameWritable 7
    · rw [slotOut]
      exact subSlot s e.calleeSeparate 56 (by decide)
  obtain ⟨ret, called, outMem, resume, stackOut, runningOut, ok, preserved, _⟩ :=
    SpaceARM64.core_equal (spaceBase base) start core
  refine ⟨start, ret, fetched, called, resume.trans lr, runningOut, stackOut.trans stack,
    ok, ?_, ?_, ?_, ?_, slotIn, slotOut⟩
  · exact (preserved 19 (by decide) (by decide)).trans conn
  · exact (preserved 20 (by decide) (by decide)).trans ix
  · exact (preserved 21 (by decide) (by decide)).trans earliest
  · rw [outMem, mem, input, slotOut]
    rfl

theorem first_space_equal : FirstSpaceExpected := by
  intro base s e
  obtain ⟨start, ret, pre, leaf, pc, running, stack, status, conn, index, incumbent,
    memory, _, _⟩ := first_space_pointers_equal base s e
  exact ⟨start, ret, pre, leaf, pc, running, stack, status, conn, index, incumbent, memory⟩

end Quic.SetLossTimer.ARM64
