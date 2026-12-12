import Proofs.QuicDerIntPutRISCV64Copy

set_option maxRecDepth 100000

noncomputable section
namespace Quic.DerIntPut.RISCV64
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
    exact same (h.outputNoSynonym a out q (BitVec.eq_of_toNat_eq eq.symm)).symm

theorem lenWordOther {l s} (h : Loaded l s) (m : RAMMachine) (a v : Address)
    (outside : ¬ (region (key l s).written 8).Contains a) :
    liveByte s (patchWord m (s.physicalAt (key l s).written) v) a = liveByte s m a := by
  unfold liveByte
  rw [patchWord_outside]
  intro i hi eq
  have pt : s.physicalAt a = s.physicalAt (address (key l s).written i) := by
    rw [h.lengthPhysical i hi]
    exact BitVec.eq_of_toNat_eq eq
  have wr := contains_address h.geometry.writtenValid hi
  exact outside ((h.outputNoSynonym _ (Or.inr wr) a pt.symm).symm ▸ wr)

theorem mappedWordAgrees (s : Guest) (m t : RAMMachine) (a : Address) (n : Nat)
    (h : ∀ i < n, liveByte s t (address a i) = liveByte s m (address a i)) :
    mappedBytes (view s t) a n = mappedBytes (view s m) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : liveByte s t a = liveByte s m a := by simpa [address_zero] using h 0 (by omega)
    cases n with
    | zero => exact h0
    | succ n =>
      have r : mappedBytes (view s t) (a + 1#64) (n+1) =
          mappedBytes (view s m) (a + 1#64) (n+1) := by
        apply ih
        intro i hi
        rw [show a + 1#64 = address a 1 from rfl, address_add]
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
    have phys : s.physicalAt (address a i) = address (s.physicalAt a) i := h.lengthPhysical i hi
    rw [phys]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte m _ v i hi)
  change mappedBytes (view s t) a 8 = v
  conv => lhs; arg 2; rw [← address_zero a]
  simp only [mappedBytes, view, address_next]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem destDistinct {l s} (h : Loaded l s) {i j : Nat} (hi : i < 35) (hj : j < 35)
    (neq : i ≠ j) : address (key l s).dst i ≠ address (key l s).dst j := by
  intro eq
  have q := congrArg BitVec.toNat eq
  rw [address_nat h.geometry.destinationValid hi, address_nat h.geometry.destinationValid hj] at q
  omega

theorem copyLength {l s} (h : Loaded l s) (n : Nat) (hn : (key l s).prefixSize + n ≤ 35) :
    mappedBytes (view s (copyMem (key l s) s n)) (key l s).written 8 =
      BitVec.ofNat 64 (contentSize (key l s) + 2) := by
  let p := key l s
  change p.prefixSize + n ≤ 35 at hn
  induction n with
  | zero => rw [copyMem,headerMem, lenWordRead h]
  | succ n ih =>
    rw [copyMem, ← ih (by omega)]
    apply mappedWordAgrees
    intro i hi
    have wr := contains_address h.geometry.writtenValid hi
    have dst := contains_address h.geometry.destinationValid (show p.prefixSize + n < 35 by omega)
    have sep : address p.written i ≠ address p.dst (p.prefixSize + n) :=
      fun eq => h.geometry.destinationWritten _ dst (eq ▸ wr)
    rw [show patchRAM _ _ _ = destByte s (copyMem p s n) (address p.dst (p.prefixSize + n))
      (liveByte s s.machine (address p.src (p.skip + n))) from rfl, readByteWrite h _ _ _ _ (Or.inl dst),
      if_neg sep]

theorem copyHeader {l s} (h : Loaded l s) (n : Nat) (hn : (key l s).prefixSize + n ≤ 35)
    (j : Nat) (hj : j < (key l s).prefixSize) :
    liveByte s (copyMem (key l s) s n) (address (key l s).dst j) =
      liveByte s (headerMem (key l s) s) (address (key l s).dst j) := by
  let p := key l s
  change p.prefixSize + n ≤ 35 at hn
  change j < p.prefixSize at hj
  induction n with
  | zero => rfl
  | succ n ih =>
    change liveByte s (destByte s (copyMem p s n) (address p.dst (p.prefixSize + n))
      (liveByte s s.machine (address p.src (p.skip + n)))) (address p.dst j) = _
    have dst := contains_address h.geometry.destinationValid (show p.prefixSize + n < 35 by omega)
    rw [readByteWrite h _ _ _ _ (Or.inl dst),
      if_neg (destDistinct h (by omega) (by omega) (by omega))]
    exact ih (by omega)

theorem copyPayload {l s} (h : Loaded l s) (n : Nat) (hn : (key l s).prefixSize + n ≤ 35)
    (j : Nat) (hj : j < n) :
    liveByte s (copyMem (key l s) s n) (address (key l s).dst ((key l s).prefixSize + j)) =
      liveByte s s.machine (address (key l s).src ((key l s).skip + j)) := by
  let p := key l s
  change p.prefixSize + n ≤ 35 at hn
  induction n with
  | zero => omega
  | succ n ih =>
    change liveByte s (destByte s (copyMem p s n) (address p.dst (p.prefixSize + n))
      (liveByte s s.machine (address p.src (p.skip + n)))) (address p.dst (p.prefixSize + j)) = _
    have dst := contains_address h.geometry.destinationValid (show p.prefixSize + n < 35 by omega)
    by_cases e : j = n
    · subst j
      rw [readByteWrite h _ _ _ _ (Or.inl dst), if_pos rfl]
    · rw [readByteWrite h _ _ _ _ (Or.inl dst),
        if_neg (destDistinct h (by omega) (by omega) (by simpa using e))]
      exact ih (by omega) (by omega)

theorem headerBytes {l s} (h : Loaded l s) :
    slice (liveByte s (headerMem (key l s) s)) (key l s).dst (key l s).prefixSize =
      [2, UInt8.ofNat (contentSize (key l s))] ++ (if (key l s).pad then [0] else []) := by
  let p := key l s
  let v := BitVec.ofNat 8 (contentSize p)
  let tag := destByte s s.machine p.dst 2#8
  let pad := if p.pad then destByte s tag (address p.dst 2) 0#8 else tag
  let head := destByte s pad (address p.dst 1) v
  have wsp (j : Nat) (hj : j < 3) : (region p.dst 35).Contains (address p.dst j) :=
    contains_address h.geometry.destinationValid (by omega)
  have wd (j : Nat) (hj : j < 3) : Writable p (address p.dst j) := Or.inl (wsp j hj)
  have w0 : Writable p p.dst := by simpa [address_zero] using wd 0 (by decide)
  have ra (j : Nat) (hj : j < 3) :
      liveByte s (headerMem p s) (address p.dst j) = liveByte s head (address p.dst j) :=
    lenWordOther h head _ _ (fun a => h.geometry.destinationWritten _ (wsp j hj) a)
  have read0 : liveByte s (headerMem p s) p.dst = 2#8 := by
    have r0 := ra 0 (by decide)
    rw [address_zero] at r0
    rw [r0]
    have ne1 : p.dst ≠ address p.dst 1 :=
      by simpa [address_zero] using destDistinct h (i := 0) (j := 1) (by decide) (by decide) (by decide)
    have ne2 : p.dst ≠ address p.dst 2 :=
      by simpa [address_zero] using destDistinct h (i := 0) (j := 2) (by decide) (by decide) (by decide)
    rw [show liveByte s head p.dst = liveByte s pad p.dst by
      unfold head; rw [readByteWrite h _ _ _ _ (wd 1 (by decide)), if_neg ne1]]
    by_cases sp : p.pad = true
    · simp only [pad,sp,if_true]
      rw [readByteWrite h _ _ _ _ (wd 2 (by decide)), if_neg ne2]
      unfold tag
      rw [readByteWrite h _ _ _ _ w0, if_pos rfl]
    · simp [pad,sp]
      unfold tag
      rw [readByteWrite h _ _ _ _ w0, if_pos rfl]
  have read1 : liveByte s (headerMem p s) (address p.dst 1) = v := by
    rw [ra 1 (by decide)]
    unfold head
    rw [readByteWrite h _ _ _ _ (wd 1 (by decide)), if_pos rfl]
  have read2 (sp : p.pad = true) : liveByte s (headerMem p s) (address p.dst 2) = 0#8 := by
    rw [ra 2 (by decide)]
    unfold head
    rw [readByteWrite h _ _ _ _ (wd 1 (by decide)), if_neg (destDistinct h (by decide) (by decide) (by decide))]
    simp only [pad, sp, if_true]
    rw [readByteWrite h _ _ _ _ (wd 2 (by decide)), if_pos rfl]
  have a1 : p.dst + 1#64 = address p.dst 1 := rfl
  have a2 : address p.dst 1 + 1#64 = address p.dst 2 := address_next _ _
  change slice (liveByte s (headerMem p s)) p.dst p.prefixSize =
    [2, UInt8.ofNat (contentSize p)] ++ (if p.pad then [0] else [])
  by_cases hp : p.pad = true
  · simp [Public.prefixSize,hp,slice,read0,a1,a2,read1,read2 hp,v] <;> first | rfl | constructor <;> rfl
  · simp [Public.prefixSize,hp,slice,read0,a1,read1,v] <;> rfl

theorem slice_append (m : Address → BitVec 8) (a : Address) (i j : Nat) :
    slice m a (i + j) = slice m a i ++ slice m (address a i) j := by
  induction i generalizing a with
  | zero => simp [slice, address_zero]
  | succ i ih =>
    rw [Nat.succ_add, slice, slice, ih, List.cons_append]
    rw [show a + (1 : Address) = address a 1 from rfl, address_add, Nat.add_comm 1]


theorem copyBytes {l s} (h : Loaded l s) (n : Nat) (hn : (key l s).prefixSize + n ≤ 35) :
    slice (liveByte s (copyMem (key l s) s n)) (key l s).dst ((key l s).prefixSize + n) =
      [2, UInt8.ofNat (contentSize (key l s))] ++ (if (key l s).pad then [0] else []) ++
      slice (liveByte s s.machine) (address (key l s).src (key l s).skip) n := by
  let p := key l s
  change slice (liveByte s (copyMem p s n)) p.dst (p.prefixSize + n) = _
  rw [slice_append]
  have h₁ : slice (liveByte s (copyMem p s n)) p.dst p.prefixSize =
      slice (liveByte s (headerMem p s)) p.dst p.prefixSize :=
    slice_ext _ _ _ _ (fun j hj => copyHeader h n hn j hj)
  have h₂ : slice (liveByte s (copyMem p s n)) (address p.dst p.prefixSize) n =
      slice (liveByte s s.machine) (address p.src p.skip) n := by
    have move (base₁ base₂ : Address) (i : Nat)
        (rel : ∀ j < i, liveByte s (copyMem p s n) (address base₁ j) =
          liveByte s s.machine (address base₂ j)) :
        slice (liveByte s (copyMem p s n)) base₁ i = slice (liveByte s s.machine) base₂ i := by
      induction i generalizing base₁ base₂ with
      | zero => rfl
      | succ i ih =>
        have rel0 := rel 0 (by omega)
        rw [address_zero, address_zero] at rel0
        simp only [slice, rel0, List.cons.injEq, true_and]
        apply ih
        intro k hk
        simpa only [show base₁ + (1 : Address) = address base₁ 1 from rfl,
          show base₂ + (1 : Address) = address base₂ 1 from rfl, address_add, Nat.add_comm 1 k] using
          rel (k+1) (by omega)
    apply move
    intro i hi
    rw [address_add,address_add]
    exact copyPayload h n hn i hi
  rw [h₁,h₂]
  exact congrArg (fun x => x ++ slice (liveByte s s.machine) (address p.src p.skip) n) (headerBytes h)

theorem headerFrame {l s} (h : Loaded l s) (a : Address)
    (hd : ¬(region (key l s).dst (key l s).prefixSize).Contains a)
    (hw : ¬(region (key l s).written 8).Contains a) :
    liveByte s (headerMem (key l s) s) a = liveByte s s.machine a := by
  let p := key l s
  let tag := destByte s s.machine p.dst 2#8
  let pad := if p.pad then destByte s tag (address p.dst 2) 0#8 else tag
  let pre := destByte s pad (address p.dst 1) (BitVec.ofNat 8 (contentSize p))
  let v := BitVec.ofNat 64 (contentSize p + 2)
  change liveByte s (patchWord pre (s.physicalAt p.written) v) a = _
  rw [lenWordOther h pre a v hw]
  have within (j : Nat) (hj : j < p.prefixSize) :
      (region p.dst p.prefixSize).Contains (address p.dst j) := by
    have valid := h.geometry.destinationValid
    have bound := prefixSize_bound p
    apply contains_address
    · change p.dst.toNat + 35 ≤ 2^64 at valid
      change p.dst.toNat + p.prefixSize ≤ 2^64
      omega
    · exact hj
  have apart (j : Nat) (hj : j < p.prefixSize) : a ≠ address p.dst j :=
    fun e => hd (e ▸ within j hj)
  have wr (j : Nat) (hj : j < 3) : Writable p (address p.dst j) :=
    Or.inl (contains_address h.geometry.destinationValid (by omega))
  have h1 : 1 < p.prefixSize := by unfold Public.prefixSize; split <;> decide
  have sep0 : a ≠ p.dst := by simpa [address_zero] using apart 0 (by omega)
  have wr0 : Writable p p.dst := by simpa [address_zero] using wr 0 (by decide)
  unfold pre
  rw [readByteWrite h _ _ _ _ (wr 1 (by decide)), if_neg (apart 1 h1)]
  by_cases hp : p.pad = true
  · have h2 : 2 < p.prefixSize := by simp [Public.prefixSize,hp]
    simp only [pad,hp,if_true]
    rw [readByteWrite h _ _ _ _ (wr 2 (by decide)), if_neg (apart 2 h2)]
    unfold tag
    rw [readByteWrite h _ _ _ _ wr0, if_neg sep0]
  · simp [pad,hp]
    unfold tag
    rw [readByteWrite h _ _ _ _ wr0, if_neg sep0]

theorem copyFrame {l s} (h : Loaded l s) (n : Nat) (hn : (key l s).prefixSize + n ≤ 35)
    (a : Address) (hd : ¬(region (key l s).dst ((key l s).prefixSize + n)).Contains a)
    (hw : ¬(region (key l s).written 8).Contains a) :
    liveByte s (copyMem (key l s) s n) a = liveByte s s.machine a := by
  let p := key l s
  change p.prefixSize + n ≤ 35 at hn
  change ¬(region p.dst (p.prefixSize + n)).Contains a at hd
  induction n with
  | zero => exact headerFrame h a hd hw
  | succ n ih =>
    change liveByte s (destByte s (copyMem p s n) (address p.dst (p.prefixSize + n))
      (liveByte s s.machine (address p.src (p.skip + n)))) a = _
    have dst := contains_address h.geometry.destinationValid (show p.prefixSize + n < 35 by omega)
    have valid := h.geometry.destinationValid
    have here : (region p.dst (p.prefixSize + (n+1))).Contains (address p.dst (p.prefixSize + n)) := by
      apply contains_address
      · change p.dst.toNat + 35 ≤ 2^64 at valid
        change p.dst.toNat + (p.prefixSize + (n+1)) ≤ 2^64
        omega
      · omega
    have apart : a ≠ address p.dst (p.prefixSize + n) := fun eq => hd (eq ▸ here)
    rw [readByteWrite h _ _ _ _ (Or.inl dst), if_neg apart]
    exact ih (by omega) (fun small => hd (contains_mono (by omega) small))

end Quic.DerIntPut.RISCV64
