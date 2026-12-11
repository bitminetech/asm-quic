import Expected.QuicTPIntARM64Pipeline
import Proofs.QuicTPIntARM64StageFrame
import Proofs.QuicTPIntARM64StageBridge
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (subApart separateOffset apartSymm)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem atPlus (a : Word) (i j : Nat) :
    copyAt (copyAt a i) j = copyAt a (i+j) := by
  simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stackAligned (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have mask : s.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, mask]

private theorem writerStageEntry {base : Word} {stage : Fin 3} {s : State}
    (f : ScratchFrame base s.sp s.mem) (pc : s.pc = addr base (writerSetup stage))
    (live : s.status = .Running) (bound : (ptr s 1).toNat < 2^62) :
    WriterEntry base stage s := by
  have slice (a : Word) (n : Nat) (h : apart a n s.sp 176) : apart a n s.sp 80 := by
    simpa only [BitVec.add_zero] using subApart h
      (i := 0) (j := 0) (m := n) (n := 80) (by omega) (by decide)
  exact ⟨f.image, f.writerImage, pc, live, f.aligned, by have := f.extent; omega,
    slice _ _ f.wrapperStack, slice _ _ f.writerStack,
    f.read 32 8 (by decide), f.read 40 8 (by decide), f.write 32 8 (by decide),
    f.write 40 8 (by decide), f.write 64 8 (by decide), f.write 48 16 (by decide), bound, f.writerExtent⟩

private def imageOf (ws : List (BitVec 32)) (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin ws.length, let a := addr base i.val
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = ws[i.val]

private theorem outsideImage {m t : Memory} (ws : List (BitVec 32)) (base : Word)
    (cells : ∀ j, j < 4 * ws.length → t.cells (copyAt base j) = m.cells (copyAt base j))
    (image : imageOf ws base m) : imageOf ws base t := by
  intro i
  obtain ⟨aligned, perm, bytes⟩ := image i
  have atByte (j : Nat) (hj : j < 4) :
      t.cells (addr base i.val + BitVec.ofNat 64 j) =
        m.cells (addr base i.val + BitVec.ofNat 64 j) := by
    change t.cells (copyAt (copyAt base (4*i.val)) j) = m.cells (copyAt (copyAt base (4*i.val)) j)
    rw [atPlus]
    apply cells
    have := i.isLt
    omega
  refine ⟨aligned, ?_, ?_⟩
  · dsimp only at perm ⊢
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc] at perm ⊢
    have a0 : t.cells (addr base i.val) = m.cells (addr base i.val) := by simpa using atByte 0 (by decide)
    rw [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [a0, atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide)]
    exact perm
  · dsimp only at bytes ⊢
    simp only [Memory.read32, Memory.read8, atByte 0 (by decide), atByte 1 (by decide),
      atByte 2 (by decide), atByte 3 (by decide)] at bytes ⊢
    exact bytes

private theorem wireWidth (s : State) (bound : (ptr s 1).toNat < 2^62) :
    (Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) bound).length ≤ 8 := by
  rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
  exact widthRange s

theorem staging_call_equal : StagingCallExpected := by
  intro base stage s cursor bound f pc live dst room
  let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) bound
  have small : wire.length ≤ 8 := wireWidth s bound
  let entry := writerStageEntry f pc live bound
  have stageEntry : StageEntry base stage s := by
    refine ⟨entry, stackAligned s f.aligned, f.read 64 8 (by decide), f.read 48 8 (by decide),
      ?_, ?_, ?_, ?_⟩
    · intro i hi
      change s.mem.canRead (copyAt (copyAt s.sp 56) i) 1 = true
      rw [atPlus]
      exact f.read (56+i) 1 (by omega)
    · intro i hi
      rw [dst, atPlus]
      exact f.write (cursor+i) 1 (by omega)
    · rw [dst]
      simpa only [BitVec.add_zero] using subApart f.wrapperStack
        (i := 0) (j := cursor) (m := 400) (n := 8) (by decide) (by omega)
    · rw [dst]
      exact apartSymm (separateOffset (i := cursor) (j := 56) (m := 8) (n := 8) s.sp (by omega) (by decide))
  obtain ⟨a, r, t, tr, started, called, copied, exit, running, sp, memory, endPtr, kept⟩ :=
    stage_equal base stage s stageEntry
  obtain ⟨write, read, unchanged⟩ := stage_frame_equal s wire
  have mem : t.mem = stageMem s wire := memory
  have same {code : Word} {n : Nat} (sep : apart code n s.sp 176) (i : Nat) (hi : i < n) :
      (stageMem s wire).cells (copyAt code i) = s.mem.cells (copyAt code i) := by
    apply unchanged
    · intro ⟨j, hj, e⟩
      change copyAt code i = copyAt (copyAt s.sp 32) j at e
      rw [atPlus] at e
      exact sep i hi (32+j) (by omega) e
    · intro ⟨j, hj, e⟩
      rw [dst, atPlus] at e
      exact sep i hi (cursor+j) (by omega) e
  have frame : ScratchFrame base t.sp t.mem := by
    rw [sp, mem]
    exact ⟨outsideImage words base (same f.wrapperStack) f.image,
      outsideImage Quic.Vput.ARM64.words (writerBase base) (same f.writerStack) f.writerImage,
      f.wrapperStack, f.writerStack, fun i n h => read _ _ (f.read i n h),
      fun i n h => (write _ _).trans (f.write i n h), f.aligned, f.extent, f.writerExtent⟩
  refine ⟨t, ⟨a, r, tr, started, called, copied⟩, exit, running, sp, ?_, frame, mem, kept⟩
  rw [endPtr, dst, atPlus]

end Quic.TPInt.ARM64
