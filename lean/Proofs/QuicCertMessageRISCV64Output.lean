import Proofs.QuicCertMessageRISCV64Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem readByteWrite {l s} (h : Loaded l s) (m : RAMMachine) (a q : Address) (v : BitVec 8)
    (out : Writable (key l s) a) :
    liveByte s (patchRAM m (s.physicalAt a) v) q = if q = a then v else liveByte s m q := by
  by_cases same : q = a
  · subst q
    rw [if_pos rfl]
    unfold liveByte
    rw [patchRAM_at]
    rfl
  · rw [if_neg same]
    unfold liveByte
    rw [patchRAM_outside]
    intro eq
    exact same (h.noSynonym a out q (BitVec.eq_of_toNat_eq eq.symm)).symm

theorem lenWordOther {l s} (h : Loaded l s) (m : RAMMachine) (a v : Address)
    (outside : ¬ (writtenRegion (key l s)).Contains a) :
    liveByte s (patchWord m (s.physicalAt (key l s).written) v) a = liveByte s m a := by
  unfold liveByte
  rw [patchWord_outside]
  intro i hi eq
  have pt : s.physicalAt a = s.physicalAt (address (key l s).written i) := by
    rw [h.writtenContiguous i hi]
    exact BitVec.eq_of_toNat_eq eq
  have wr := inside_offset h.geometry.validWritten hi
  exact outside ((h.noSynonym _ (Or.inr wr) a pt.symm).symm ▸ wr)

theorem lenWordRead {l s} (h : Loaded l s) (m : RAMMachine) (v : Address) :
    mappedBytes (view s (patchWord m (s.physicalAt (key l s).written) v)) (key l s).written 8 = v := by
  let a := (key l s).written
  let t := patchWord m (s.physicalAt a) v
  have read (i : Nat) (hi : i < 8) :
      liveByte s t (address a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold liveByte
    have phys : s.physicalAt (address a i) = address (s.physicalAt a) i := h.writtenContiguous i hi
    rw [phys]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte m _ v i hi)
  change mappedBytes (view s t) a 8 = v
  conv => lhs; arg 2; rw [← addrZero a]
  simp only [mappedBytes, view, addOne]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp


theorem outputDistinct {l s} (h : Loaded l s) (ok : successful (key l s))
    {i j : Nat} (hi : i < size (key l s)) (hj : j < size (key l s)) (different : i ≠ j) :
    address (output (key l s)) i ≠ address (output (key l s)) j :=
  fun same => different (offset_unique (output_valid h.geometry ok)
    (by rwa [output_size ok]) (by rwa [output_size ok]) same)

theorem liveExt (s : Guest) {m t : RAMMachine} (h : m.mem = t.mem) (a : Address) :
    liveByte s m a = liveByte s t a := by simp [liveByte, h]

theorem wordExt (s : Guest) {m t : RAMMachine} (h : m.mem = t.mem) (a : Address) :
    mappedBytes (view s m) a 8 = mappedBytes (view s t) a 8 :=
  mappedWordAgrees s t m a 8 (fun _ _ => liveExt s h _)

theorem headerOutside {l s} (h : Loaded l s) (ok : successful (key l s))
    (m : RAMMachine) (n : Address) (q : Address)
    (apart : ∀ i < 11, q ≠ address (output (key l s)) i) :
    liveByte s (headerMemory s (key l s) m n) q = liveByte s m q := by
  have w (i : Nat) (hi : i < 11) := outputWritable h ok i (by unfold size messageSize; omega)
  unfold headerMemory headerPrefix headerSuffix
  rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (apart 9 (by decide)),
    readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (apart 10 (by decide)),
    readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (apart 8 (by decide)),
    readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (apart 6 (by decide)),
    readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (apart 7 (by decide)),
    readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (apart 5 (by decide)),
    readByteWrite h _ _ _ _ (w 4 (by decide)), if_neg (apart 4 (by decide)),
    readByteWrite h _ _ _ _ (w 2 (by decide)), if_neg (apart 2 (by decide)),
    readByteWrite h _ _ _ _ (w 3 (by decide)), if_neg (apart 3 (by decide)),
    readByteWrite h _ _ _ _ (w 1 (by decide)), if_neg (apart 1 (by decide)),
    readByteWrite h _ _ _ _ (w 0 (by decide)), if_neg (apart 0 (by decide))]

private theorem lowEq (n : Address) :
    UInt8.ofBitVec (n.truncate 8) = UInt8.ofNat n.toNat := rfl

private theorem highEq (n : Address) :
    UInt8.ofBitVec ((n >>> 8).truncate 8) = UInt8.ofNat (n.toNat / 256) := by
  rw [lowEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem headerBytes {l s} (h : Loaded l s) (ok : successful (key l s)) (m : RAMMachine) :
    snapshot (liveByte s (headerMemory s (key l s) m (BitVec.ofNat 64 (key l s).count)))
        (output (key l s)) 11 = header (key l s).count := by
  let k := key l s
  let n := BitVec.ofNat 64 k.count
  have small : k.count ≤ 512 := ((status_success _).mp ok).2.1
  have nEq : n.toNat = k.count := Nat.mod_eq_of_lt (by omega)
  have plus5 : (n + 5#64).toNat = k.count + 5 := by
    rw [BitVec.toNat_add, nEq]; apply Nat.mod_eq_of_lt; change k.count + 5 < 2^64; omega
  have plus9 : (n + 9#64).toNat = k.count + 9 := by
    rw [BitVec.toNat_add, nEq]; apply Nat.mod_eq_of_lt; change k.count + 9 < 2^64; omega
  have w (i : Nat) (hi : i < 11) := outputWritable h ok i (by unfold size messageSize; omega)
  have neq (i j : Nat) (hi : i < 11) (hj : j < 11) (hne : i ≠ j) :
      address (output k) i ≠ address (output k) j :=
    outputDistinct h ok (by change i < size k; unfold size messageSize; omega)
      (by change j < size k; unfold size messageSize; omega) hne
  change snapshot (liveByte s (headerMemory s k m n)) (output k) 11 = header k.count
  apply List.ext_getElem
  · rw [snapshot_length, header_length]
  · intro i hi hj
    rw [snapshot_length] at hi
    have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [snapshot_item]
    all_goals unfold headerMemory headerPrefix headerSuffix
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 0 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 0 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 0 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 0 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 0 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (neq 0 5 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 4 (by decide)), if_neg (neq 0 4 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 2 (by decide)), if_neg (neq 0 2 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 3 (by decide)), if_neg (neq 0 3 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 1 (by decide)), if_neg (neq 0 1 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 0 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 1 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 1 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 1 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 1 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 1 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (neq 1 5 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 4 (by decide)), if_neg (neq 1 4 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 2 (by decide)), if_neg (neq 1 2 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 3 (by decide)), if_neg (neq 1 3 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 1 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 2 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 2 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 2 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 2 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 2 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (neq 2 5 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 4 (by decide)), if_neg (neq 2 4 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 2 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 3 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 3 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 3 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 3 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 3 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (neq 3 5 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 4 (by decide)), if_neg (neq 3 4 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 2 (by decide)), if_neg (neq 3 2 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 3 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 4 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 4 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 4 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 4 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 4 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_neg (neq 4 5 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 4 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 5 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 5 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 5 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 5 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_neg (neq 5 7 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 5 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 6 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 6 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 6 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 7 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 7 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_neg (neq 7 8 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 6 (by decide)), if_neg (neq 7 6 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 7 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 8 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_neg (neq 8 10 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 8 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]
    · rw [readByteWrite h _ _ _ _ (w 9 (by decide)), if_neg (neq 10 9 (by decide) (by decide) (by decide)),
        readByteWrite h _ _ _ _ (w 10 (by decide)), if_pos rfl]
      simp [header, u24, lowEq, highEq, nEq, plus5, plus9, Nat.shiftRight_eq_div_pow]

theorem preserveCopy {l s} (h : Loaded l s) (ok : successful (key l s)) (m : RAMMachine)
    (n : Nat) (hn : n ≤ (key l s).count) (a : Address)
    (apart : ∀ i < n, a ≠ address (output (key l s)) (11 + i)) :
    liveByte s (copyMem (key l s) s m n) a = liveByte s m a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := outputWritable h ok (11+n) (by unfold size messageSize; omega)
    rw [copyMem]
    rw [readByteWrite h _ _ _ _ w, if_neg (apart n (by omega))]
    exact ih (by omega) (fun i hi => apart i (by omega))

theorem copiedByte {l s} (h : Loaded l s) (ok : successful (key l s)) (m : RAMMachine)
    (n : Nat) (hn : n ≤ (key l s).count) (i : Nat) (hi : i < n) :
    liveByte s (copyMem (key l s) s m n) (address (output (key l s)) (11 + i)) =
      liveByte s s.machine (address (input (key l s)) i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have w := outputWritable h ok (11+n) (by unfold size messageSize; omega)
    rw [copyMem]
    rw [readByteWrite h _ _ _ _ w]
    by_cases hit : i = n
    · subst i
      rw [if_pos rfl]
    · rw [if_neg (outputDistinct h ok (by unfold size messageSize; omega)
        (by unfold size messageSize; omega) (by omega))]
      exact ih (by omega) (by omega)

theorem tailOutside {l s} (h : Loaded l s) (ok : successful (key l s))
    (m : RAMMachine) (q : Address)
    (out : ¬ (writtenRegion (key l s)).Contains q)
    (a : q ≠ address (output (key l s)) (11 + (key l s).count))
    (b : q ≠ address (output (key l s)) (12 + (key l s).count)) :
    liveByte s (tailMemory s (key l s) m) q = liveByte s m q := by
  rw [tailMemory, lenWordOther h _ _ _ out]
  rw [readByteWrite h _ _ _ _ (outputWritable h ok _ (by unfold size messageSize; omega)), if_neg b,
    readByteWrite h _ _ _ _ (outputWritable h ok _ (by unfold size messageSize; omega)), if_neg a]

end Quic.CertMessage.RISCV64
