import Proofs.QuicDerWrapRISCV64Publish

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def destByte (s : Guest) (m : RAMMachine) (a : Address) (v : BitVec 8) :=
  patchRAM m (s.physicalAt a) v

theorem readByteWrite {l s} (h : Loaded l s) (m : RAMMachine) (a q : Address) (v : BitVec 8)
    (out : Writable (key l s) a) :
    liveByte s (destByte s m a v) q = if q = a then v else liveByte s m q := by
  by_cases same : q = a
  · subst q
    rw [if_pos rfl]
    unfold liveByte destByte
    rw [patchRAM_at]
    rfl
  · rw [if_neg same]
    unfold liveByte destByte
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

theorem mappedWordAgrees (s : Guest) (m t : RAMMachine) (a : Address) (n : Nat)
    (h : ∀ i < n, liveByte s t (address a i) = liveByte s m (address a i)) :
    mappedBytes (view s t) a n = mappedBytes (view s m) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : liveByte s t a = liveByte s m a := by simpa [addrZero] using h 0 (by omega)
    cases n with
    | zero => exact h0
    | succ n =>
      have r : mappedBytes (view s t) (a + 1#64) (n+1) =
          mappedBytes (view s m) (a + 1#64) (n+1) := by
        apply ih
        intro i hi
        have shifted : address (a + 1#64) i = address a (i+1) := addrStep a i
        rw [shifted]
        exact h _ (by omega)
      unfold mappedBytes
      rw [r]
      exact congrArg _ h0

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

theorem outputDistinct {l s} (h : Loaded l s) {i j : Nat} (hi : i < size (key l s))
    (hj : j < size (key l s)) (different : i ≠ j) :
    address (output (key l s)) i ≠ address (output (key l s)) j :=
  fun same => different (offset_unique (output_valid h.geometry) hi hj same)

theorem spanOther {l s} (h : Loaded l s) (m : RAMMachine) (d : Address) (xs : List UInt8) (q : Address)
    (writable : ∀ j < xs.length, Writable (key l s) (address d j))
    (apart : ∀ j < xs.length, q ≠ address d j) :
    liveByte s (patchSpan s m d xs) q = liveByte s m q := by
  induction xs generalizing d m with
  | nil => rfl
  | cons x xs ih =>
    rw [patchSpan, ih]
    · have w : Writable (key l s) d := by simpa only [addrZero] using writable 0 (by simp)
      have sep : q ≠ d := by simpa only [addrZero] using apart 0 (by simp)
      exact (readByteWrite h m d q x.toBitVec w).trans (if_neg sep)
    · intro j hj
      rw [addrStep]
      exact writable (j+1) (by simp; omega)
    · intro j hj
      rw [addrStep]
      exact apart (j+1) (by simp; omega)

theorem spanByte {l s} (h : Loaded l s) (m : RAMMachine) (d : Address) (xs : List UInt8) (i : Nat)
    (inside : i < xs.length) (writable : ∀ j < xs.length, Writable (key l s) (address d j))
    (unique : ∀ j < xs.length, ∀ k < xs.length, j ≠ k → address d j ≠ address d k) :
    liveByte s (patchSpan s m d xs) (address d i) = xs[i].toBitVec := by
  induction xs generalizing d m i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [patchSpan, spanOther h]
      · have w : Writable (key l s) d := by simpa only [addrZero] using writable 0 (by simp)
        simpa only [addrZero, List.getElem_cons_zero, if_pos rfl] using
          readByteWrite h m d d x.toBitVec w
      · intro j hj
        rw [addrStep]
        exact writable (j+1) (by simp; omega)
      · intro j hj
        rw [addrStep]
        exact unique 0 (by simp) (j+1) (by simp; omega) (by omega)
    | succ i =>
      simp only [patchSpan, List.getElem_cons_succ, ← addrStep d i]
      apply ih
      · intro j hj
        rw [addrStep]
        exact writable (j+1) (by simp; omega)
      · intro j hj k hk neq
        rw [addrStep, addrStep]
        exact unique (j+1) (by simp; omega) (k+1) (by simp; omega) (by omega)

theorem preserveCopy {l s} (h : Loaded l s) (n : Nat) (hn : n ≤ (key l s).count) (a : Address)
    (apart : ∀ i < n, a ≠ address (output (key l s)) (headerSize (key l s).count + i)) :
    liveByte s (copyMem (key l s) s (initialMemory (key l s) s) n) a =
      liveByte s (initialMemory (key l s) s) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := outputWritable h (headerSize (key l s).count+n) (by unfold size; omega)
    rw [copyMem]
    change liveByte s (destByte s _ _ _) a = _
    rw [readByteWrite h _ _ _ _ w, if_neg (apart n (by omega))]
    exact ih (by omega) (fun i hi => apart i (by omega))

theorem writtenOther {l s} (h : Loaded l s) (n : Nat) (hn : n ≤ (key l s).count) :
    mappedBytes (view s (copyMem (key l s) s (initialMemory (key l s) s) n)) (key l s).written 8 =
      BitVec.ofNat 64 (size (key l s)) := by
  rw [mappedWordAgrees s (initialMemory (key l s) s)]
  · exact lenWordRead h _ _
  · intro i hi
    apply preserveCopy h n hn
    intro j hj eq
    have w : (writtenRegion (key l s)).Contains (address (key l s).written i) :=
      inside_offset h.geometry.validWritten hi
    have d := output_contains h.geometry (inside_offset (output_valid h.geometry)
      (show headerSize (key l s).count + j < size (key l s) from by unfold size; omega))
    apply h.geometry.outputsSeparate (address (output (key l s)) (headerSize (key l s).count + j)) d
    rwa [← eq]

theorem encodedByte {l s} (h : Loaded l s) (n : Nat) (hn : n ≤ (key l s).count) (i : Nat)
    (hi : i < headerSize (key l s).count) :
    liveByte s (copyMem (key l s) s (initialMemory (key l s) s) n) (address (output (key l s)) i) =
      ((headerBytes (key l s) s)[i]'(by simpa only [headerBytes,header_length] using hi)).toBitVec := by
  have fit : i < size (key l s) := by unfold size; omega
  rw [preserveCopy h n hn _ (fun j hj => outputDistinct h fit (by unfold size; omega) (by omega))]
  unfold initialMemory
  rw [lenWordOther h]
  · apply spanByte h
    · intro j hj
      rw [headerBytes,header_length] at hj
      exact outputWritable h j (by unfold size; omega)
    · intro j hj k hk neq
      rw [headerBytes,header_length] at hj hk
      exact outputDistinct h (by unfold size; omega) (by unfold size; omega) neq
  · exact h.geometry.outputsSeparate _ (output_contains h.geometry
      (inside_offset (output_valid h.geometry) fit))

theorem copiedByte {l s} (h : Loaded l s) (n : Nat) (hn : n ≤ (key l s).count) (i : Nat) (hi : i < n) :
    liveByte s (copyMem (key l s) s (initialMemory (key l s) s) n)
      (address (output (key l s)) (headerSize (key l s).count + i)) =
      liveByte s s.machine (address (input (key l s)) i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have w := outputWritable h (headerSize (key l s).count+n) (by unfold size; omega)
    rw [copyMem]
    change liveByte s (destByte s _ _ _) _ = _
    rw [readByteWrite h _ _ _ _ w]
    by_cases hit : i = n
    · subst i
      rw [if_pos rfl]
    · rw [if_neg (outputDistinct h (by unfold size; omega) (by unfold size; omega) (by omega))]
      exact ih (by omega) (by omega)

theorem otherByte {l s} (h : Loaded l s) (a : Address)
    (od : ¬(outputRegion (key l s)).Contains a) (ow : ¬(writtenRegion (key l s)).Contains a) :
    liveByte s (copyMem (key l s) s (initialMemory (key l s) s) (key l s).count) a =
      liveByte s s.machine a := by
  have other (i : Nat) (hi : i < size (key l s)) : a ≠ address (output (key l s)) i :=
    fun same => od (same ▸ inside_offset (output_valid h.geometry) hi)
  rw [preserveCopy h _ (Nat.le_refl _) _ (fun j hj => other _ (by unfold size; omega)),
    initialMemory,lenWordOther h _ _ _ ow]
  apply spanOther h
  · intro j hj
    rw [headerBytes,header_length] at hj
    exact outputWritable h j (by unfold size; omega)
  · intro j hj
    rw [headerBytes,header_length] at hj
    exact other j (by unfold size; omega)

end Quic.DerWrap.RISCV64
