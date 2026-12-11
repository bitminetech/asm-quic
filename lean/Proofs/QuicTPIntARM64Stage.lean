import Expected.QuicTPIntARM64Stage
import Proofs.QuicTPIntARM64Copy
import Proofs.QuicTPIntARM64WriterMemory
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (frameImage write64_canRead write64_canWrite word_roundtrip separateOffset)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem bytePermission (m : Memory) (dst a : Word) (b : BitVec 8) :
    (m.write8 dst b).perm a = m.perm a := by
  by_cases eq : a = dst
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells dst with
    | none => rfl
    | some cell =>
      obtain ⟨perm, byte⟩ := cell
      cases perm <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem bytePermissionRange (m : Memory) (dst a : Word) (b : BitVec 8) (k : Nat)
    (p : Option Perm → Bool) :
    (m.write8 dst b).allPerm p a k = m.allPerm p a k := by
  induction k generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, bytePermission, ih]

theorem byteReadable (m : Memory) (dst a : Word) (b : BitVec 8) (k : Nat)
    (h : m.canRead a k = true) : (m.write8 dst b).canRead a k = true := by
  have lazy (p : Word) :
      m.isLazyFree p = false → (m.write8 dst b).isLazyFree p = false := by
    intro absent
    by_cases eq : p = dst
    · subst p
      simp only [Memory.isLazyFree, Memory.write8, if_true]
      cases m.rawPerm dst <;> rfl
    · simpa only [Memory.isLazyFree, Memory.write8, eq, if_false] using absent
  have noLazy (a : Word) (n : Nat) (before : m.allNoLazyFree a n = true) :
      (m.write8 dst b).allNoLazyFree a n = true := by
    induction n generalizing a with
    | zero => simp [Memory.allNoLazyFree]
    | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at before ⊢
      exact ⟨by simp [lazy a (by simpa using before.1)], ih _ before.2⟩
  simp only [Memory.canRead, bytePermissionRange, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, noLazy _ _ h.2⟩

private theorem encodeReadable (m : Memory) (out a : Word) (v : Word) (n k : Nat)
    (h : m.canRead a k = true) :
    (writerEncodeStores m out n v).canRead a k = true := by
  induction n generalizing m v with
  | zero => exact h
  | succ n ih => exact ih _ _ (byteReadable _ _ _ _ _ h)

private theorem encodeWritable (m : Memory) (out a : Word) (v : Word) (n k : Nat) :
    (writerEncodeStores m out n v).canWrite a k = m.canWrite a k := by
  induction n generalizing m v with
  | zero => rfl
  | succ n ih =>
    rw [writerEncodeStores, ih]
    simp [Memory.canWrite, bytePermissionRange]

private theorem encodeImage (m : Memory) (base out v : Word) (n : Nat)
    (image : HasImage base m) (sep : ∀ j, j < 400 → ∀ i, i < n →
      base + BitVec.ofNat 64 j ≠ Quic.Vput.wireAddress out i) :
    HasImage base (writerEncodeStores m out n v) := by
  induction n generalizing m v with
  | zero => exact image
  | succ n ih =>
    exact ih _ _ (copyImage _ image (fun j hj => sep j hj n (by omega)))
      (fun j hj i hi => sep j hj i (by omega))

theorem encodeCells (m : Memory) (out v a : Word) (n : Nat)
    (sep : ∀ i, i < n → a ≠ Quic.Vput.wireAddress out i) :
    (writerEncodeStores m out n v).cells a = m.cells a := by
  induction n generalizing m v with
  | zero => rfl
  | succ n ih =>
    simp only [writerEncodeStores]
    rw [ih _ _ (fun i hi => sep i (by omega))]
    simp [Memory.write8, sep n (by omega)]

theorem widthRange (s : State) : Quic.Vput.widthClass (ptr s 1) ≤ 8 := by
  rcases Quic.Vput.ARM64.width_range (ptr s 1) with h|h|h|h <;> omega

theorem offsetWire (s : State) (i : Nat) :
    Quic.Vput.wireAddress (s.sp + 48) i = copyAt (s.sp + 56) i := by
  unfold copyAt Quic.Vput.wireAddress
  rw [BitVec.ofNat_add]
  bv_omega

theorem resultReadable (s : State) (a : Word) (n : Nat)
    (ready : s.mem.canRead a n = true) : (writerResultMemory s).canRead a n = true := by
  unfold writerResultMemory
  apply encodeReadable
  unfold writerStores writeWords
  repeat' apply write64_canRead
  exact ready

theorem resultWritable (s : State) (a : Word) (n : Nat) :
    (writerResultMemory s).canWrite a n = s.mem.canWrite a n := by
  unfold writerResultMemory
  rw [encodeWritable]
  simp [writeWords, writerStores, write64_canWrite]

private theorem cursorRead (s : State) : (writerResultMemory s).read64 (s.sp + 64) = ptr s 0 := by
  let m := (writeWords s.mem (writerStores s)).write64 (s.sp + 48)
    (BitVec.ofNat 64 (Quic.Vput.widthClass (ptr s 1)))
  let w := Quic.Vput.widthClass (ptr s 1)
  have same (j : Nat) (hj : j < 8) :
      (writerResultMemory s).cells (s.sp + 64 + BitVec.ofNat 64 j) =
        m.cells (s.sp + 64 + BitVec.ofNat 64 j) := by
    change (writerEncodeStores m (s.sp + 48) w (writerTagged (ptr s 1))).cells _ = _
    apply encodeCells
    intro i hi
    rw [offsetWire, copyAt]
    exact (separateOffset (i := 56) (j := 64) (m := 8) (n := 8) s.sp (by decide) (by decide)
      i (by have := widthRange s; change i < Quic.Vput.widthClass (ptr s 1) at hi; omega) j hj).symm
  simp only [Memory.read64, Memory.read8, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]
  change m.read64 (s.sp + 64) = ptr s 0
  change ((writeWords s.mem (writerStores s)).write64 (s.sp + 48#64)
    (BitVec.ofNat 64 (Quic.Vput.widthClass (ptr s 1)))).read64 (s.sp + 64#64) = ptr s 0
  rw [Quic.CloseTimer.ARM64.write64_readOutside _ _ _ _
    (Quic.CloseTimer.ARM64.apartSymm (separateOffset (i := 48) (j := 64) (m := 8) (n := 8)
      s.sp (by decide) (by decide)))]
  exact word_roundtrip _ _ _

private theorem copyWire {m initial : Memory} {src dst : Word} (wire : List UInt8)
    (bytes : ∀ i (h : i < wire.length), m.read8 (copyAt src i) = wire[i].toBitVec) :
    copyBytes m src dst wire.length initial = stageWireMemory dst initial wire := by
  induction wire generalizing src dst initial with
  | nil => rfl
  | cons byte tail ih =>
    have first := bytes 0 (by simp)
    simp [copyAt] at first
    simp only [List.length_cons, copyBytes, stageWireMemory, first]
    apply ih
    intro i hi
    have next := bytes (i+1) (by simpa using hi)
    simp only [List.getElem_cons_succ] at next
    simpa [copyAt, Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc] using next

private theorem resultImage {base : Word} {stage : Fin 3} {s : State}
    (e : WriterEntry base stage s) : HasImage base (writerResultMemory s) := by
  let stores := writerStores s ++ [(s.sp + 48, BitVec.ofNat 64 (Quic.Vput.widthClass (ptr s 1)))]
  have first : HasImage base (writeWords s.mem stores) := by
    apply frameImage s.mem stores e.image
    intro pair h
    have off (n : Nat) (hn : n + 8 ≤ 80) : apart base 400 (s.sp + BitVec.ofNat 64 n) 8 := by
      simpa only [BitVec.add_zero] using Quic.CloseTimer.ARM64.subApart e.codeStack
        (i := 0) (j := n) (m := 400) (n := 8) (by omega) hn
    simp [stores, writerStores] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact off 32 (by decide)
    · exact off 40 (by decide)
    · exact off 64 (by decide)
    · exact off 48 (by decide)
  apply encodeImage
  · exact first
  · intro j hj i hi
    have limit := widthRange s
    have flat : 56 + i < 80 := by omega
    rw [offsetWire, copyAt, BitVec.add_assoc]
    simpa only [BitVec.ofNat_add] using e.codeStack j hj (56+i) flat

theorem stage_equal : StageExpected := by
  intro base stage s e
  obtain ⟨initial, ret, trace, setup, call, memory, status, pc, sp, live, length, bytes, regs⟩ :=
    writer_memory_reference_equal base stage s e.call
  let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) e.call.valueBound
  have size : wire.length = Quic.Vput.widthClass (ptr s 1) := by
    unfold wire
    rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
  have bound : wire.length ≤ 8 := size ▸ widthRange s
  have positive : 0 < wire.length := by
    rw [size]
    rcases Quic.Vput.ARM64.width_range (ptr s 1) with h | h | h | h <;> omega
  have src : copySource ret = s.sp + 56 := by unfold copySource; rw [sp]
  have dst : copyDestination ret = ptr s 0 := by unfold copyDestination; rw [memory, sp]; exact cursorRead s
  have entered : CopyBodyEntry base stage ret wire.length := by
    refine ⟨⟨?_, pc, live, status, ?_, ?_, ?_⟩, ?_, positive, bound, ?_, ?_, ?_, ?_⟩
    · rw [memory]
      exact resultImage e.call
    · simpa [State.spAligned, sp] using e.aligned
    · rw [sp, memory]
      exact resultReadable _ _ _ e.cursorReadable
    · rw [sp, memory]
      exact resultReadable _ _ _ e.widthReadable
    · unfold copyWidth
      rw [sp]
      exact length
    · intro i hi
      rw [src, memory]
      exact resultReadable _ _ _ (e.wireReadable i (by omega))
    · intro i hi
      rw [dst, memory, resultWritable]
      exact e.destinationWritable i (by omega)
    · intro j hj i hi
      rw [dst]
      exact e.codeDestination j hj i (by omega)
    · intro i hi j hj
      rw [src, dst]
      exact e.wireDestination i (by omega) j (by omega)
  obtain ⟨t, copied, exit, running, stack, stores, cursor, preserved⟩ :=
    copy_body_equal base stage ret wire.length entered
  rw [src, dst] at copied
  obtain ⟨initial', exec', pre, _, _, x0, x1, x2, lr, vin, capacity, _⟩ :=
    writer_equal base stage s e.call
  have same := fetchedDeterministic setup exec' rfl
  subst initial'
  refine ⟨initial, ret, t, trace, setup, call, copied, exit, running, stack.trans sp, ?_, ?_, ?_,
    pre, x0, x1, x2, lr, capacity, by rw [vin, size], sp⟩
  · rw [stores, src, dst]
    rw [copyWire wire bytes, memory]
  · rw [cursor, dst]
  · intro i lo hi
    exact (preserved i (by omega)).trans (regs i lo hi)

end Quic.TPInt.ARM64
