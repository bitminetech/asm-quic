import Expected.QuicTPIntARM64StageFrame
import Proofs.QuicTPIntARM64Stage

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem atHead (a : Word) : copyAt a 0 = a := BitVec.add_zero a

private theorem atNext (a : Word) (i : Nat) : copyAt (a + 1) i = copyAt a (i + 1) := by
  simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc, Nat.add_comm i]

private theorem frameWire (p a : Word) (m : Memory) (wire : List UInt8)
    (h : ¬ InSpan a p wire.length) : (stageWireMemory p m wire).cells a = m.cells a := by
  induction wire generalizing p m with
  | nil => rfl
  | cons b tail ih =>
    have hd : a ≠ p := by
      intro eq
      exact h ⟨0, by simp, by rwa [atHead]⟩
    simp only [stageWireMemory]
    rw [ih]
    · simp [Memory.write8, hd]
    · intro ⟨i, hi, ai⟩
      rw [atNext] at ai
      exact h ⟨i+1, by simpa using hi, ai⟩

private theorem wireRead (m : Memory) (p a : Word) (wire : List UInt8) (n : Nat)
    (h : m.canRead a n = true) : (stageWireMemory p m wire).canRead a n = true := by
  induction wire generalizing p m with
  | nil => exact h
  | cons b tail ih => exact ih _ _ (byteReadable _ _ _ _ _ h)

private theorem wireWrite (m : Memory) (p a : Word) (wire : List UInt8) (n : Nat) :
    (stageWireMemory p m wire).canWrite a n = m.canWrite a n := by
  induction wire generalizing p m with
  | nil => rfl
  | cons b tail ih =>
    rw [stageWireMemory, ih]
    simp [Memory.canWrite, bytePermissionRange]

theorem frameWord (m : Memory) (p v a : Word) (h : ¬ InSpan a p 8) :
    (m.write64 p v).cells a = m.cells a := by
  have disjoint (i : Fin 8) : a ≠ p + BitVec.ofNat 64 i.val :=
    fun eq => h ⟨i.val, i.isLt, eq⟩
  have d0 : a ≠ p := by simpa using disjoint 0
  have d1 : a ≠ p + 1#64 := disjoint 1
  have d2 : a ≠ p + 2#64 := disjoint 2
  have d3 : a ≠ p + 3#64 := disjoint 3
  have d4 : a ≠ p + 4#64 := disjoint 4
  have d5 : a ≠ p + 5#64 := disjoint 5
  have d6 : a ≠ p + 6#64 := disjoint 6
  have d7 : a ≠ p + 7#64 := disjoint 7
  simp [Memory.write64, Memory.write8, d0, d1, d2, d3, d4, d5, d6, d7]

private theorem scratchWord {s : State} {a : Word} (notScratch : ¬ InSpan a (s.sp + 32) 40)
    (off n : Nat) (bound : off+n ≤ 40) :
    ¬ InSpan a (s.sp + 32 + BitVec.ofNat 64 off) n := by
  intro ⟨i, hi, ai⟩
  exact notScratch ⟨off+i, by omega, by simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using ai⟩

theorem stage_frame_equal : StageFrameExpected := by
  intro s wire
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    exact (wireWrite _ _ _ _ _).trans (resultWritable s a n)
  · intro a n h
    exact wireRead _ _ _ _ _ (resultReadable s a n h)
  · intro a outsideScratch outsideWire
    unfold stageMem
    rw [frameWire _ _ _ _ outsideWire]
    unfold writerResultMemory
    rw [encodeCells _ _ _ _ _ ?_]
    · have slot (off : Nat) (bound : off+8 ≤ 40) :
          ¬ InSpan a (s.sp + BitVec.ofNat 64 (32+off)) 8 := by
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using scratchWord outsideScratch off 8 bound
      change ((((s.mem.write64 (s.sp + 32) (ptr s 1)).write64 (s.sp + 40) 8).write64
        (s.sp + 64) (ptr s 0)).write64 (s.sp + 48) _).cells a = _
      have a48 : ¬ InSpan a (s.sp + 48) 8 := slot 16 (by decide)
      have a64 : ¬ InSpan a (s.sp + 64) 8 := slot 32 (by decide)
      have a40 : ¬ InSpan a (s.sp + 40) 8 := slot 8 (by decide)
      have a32 : ¬ InSpan a (s.sp + 32) 8 := slot 0 (by decide)
      rw [frameWord _ _ _ _ a48, frameWord _ _ _ _ a64,
        frameWord _ _ _ _ a40, frameWord _ _ _ _ a32]
    · intro i hi eq
      rw [offsetWire] at eq
      apply scratchWord outsideScratch 24 8 (by decide)
      exact ⟨i, by have := widthRange s; omega, by simpa [BitVec.add_assoc] using eq⟩

theorem stage_bytes_equal : StageBytesExpected := by
  intro m p wire bound
  induction wire generalizing m p with
  | nil => intro i hi; simp at hi
  | cons b tail ih =>
    intro i hi
    cases i with
    | zero =>
      rw [stageWireMemory, atHead]
      have disjoint : ¬ InSpan p (p + 1) tail.length := by
        intro ⟨j, hj, eq⟩
        rw [atNext, copyAt] at eq
        have same : BitVec.ofNat 64 (j+1) = 0#64 := by bv_omega
        have sizes := congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at bound; omega)] at sizes
        change j+1 = 0 at sizes
        omega
      rw [Memory.read8, frameWire _ _ _ _ disjoint]
      simp [Memory.write8]
    | succ i =>
      rw [stageWireMemory, ← atNext]
      exact ih _ _ (by simp at bound; omega) i (by simpa using hi)

end Quic.TPInt.ARM64
