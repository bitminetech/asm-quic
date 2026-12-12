import Proofs.QuicDerIntPutARM64Copy

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address Region)

theorem read64_agrees (m t : Memory) (p : Address)
    (h : ∀ j < 8, t.read8 (address p j) = m.read8 (address p j)) :
    t.read64 p = m.read64 p := by
  simp only [Memory.read64, ← show address p 0 = p + 0#64 from rfl,
    ← show address p 1 = p + 1#64 from rfl, ← show address p 2 = p + 2#64 from rfl,
    ← show address p 3 = p + 3#64 from rfl, ← show address p 4 = p + 4#64 from rfl,
    ← show address p 5 = p + 5#64 from rfl, ← show address p 6 = p + 6#64 from rfl,
    ← show address p 7 = p + 7#64 from rfl,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem copyLength {profile} (p : Public) (g : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    (copyMem p m n).read64 p.written = BitVec.ofNat 64 (contentSize p + 2) := by
  induction n with
  | zero => exact readWordWrite _ _ _
  | succ n ih =>
    rw [copyMem, ← ih (by omega)]
    apply read64_agrees
    intro j hj
    rw [readByteWrite, if_neg]
    intro eq
    have wr := contains_address g.writtenValid hj
    have dst := contains_address g.destinationValid
      (show p.prefixSize + n < 35 by omega)
    exact g.destinationWritten _ dst (eq ▸ wr)

theorem distinctDst {profile} {p : Public} (g : EntryGeometry profile p)
    {i j : Nat} (hi : i < 35) (hj : j < 35) (neq : i ≠ j) :
    address p.dst i ≠ address p.dst j := by
  intro eq
  have q := congrArg BitVec.toNat eq
  rw [address_nat g.destinationValid hi, address_nat g.destinationValid hj] at q
  omega

theorem copyHeader {profile} (p : Public) (g : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) (j : Nat) (hj : j < p.prefixSize) :
    (copyMem p m n).read8 (address p.dst j) = (headerMem p m).read8 (address p.dst j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyMem, readByteWrite, if_neg (distinctDst g (by omega) (by omega) (by omega))]
    exact ih (by omega)

theorem copyPayload {profile} (p : Public) (g : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) (j : Nat) (hj : j < n) :
    (copyMem p m n).read8 (address p.dst (p.prefixSize + j)) =
      m.read8 (address p.src (p.skip + j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases endAt : j = n
    · subst j
      simp [copyMem, readByteWrite]
    · rw [copyMem, readByteWrite, if_neg (distinctDst g (by omega) (by omega) (by omega))]
      exact ih (by omega) (by omega)

theorem headerBytes {profile} (p : Public) (g : EntryGeometry profile p) (m : Memory) :
    slice (headerMem p m).read8 p.dst p.prefixSize =
      [2, UInt8.ofNat (contentSize p)] ++ (if p.pad then [0] else []) := by
  have apart (j : Nat) (hj : j < 3) (i : Nat) (hi : i < 8) :
      address p.dst j ≠ address p.written i := by
    have d := contains_address g.destinationValid (show j < 35 by omega)
    have w := contains_address g.writtenValid hi
    intro eq
    exact g.destinationWritten _ d (eq.symm ▸ w)
  have da (i j : Nat) (hi : i < 3) (hj : j < 3) (h : i ≠ j) :
      address p.dst i ≠ address p.dst j := distinctDst g (by omega) (by omega) h
  let v := BitVec.ofNat 8 (contentSize p)
  let n := BitVec.ofNat 64 (contentSize p + 2)
  let base := m.write8 p.dst 2
  let tag := if p.pad then base.write8 (address p.dst 2) 0 else base
  let head := tag.write8 (address p.dst 1) v
  have headWord : headerMem p m = head.write64 p.written n := rfl
  have wr (j : Nat) (hj : j < 3) :
      (headerMem p m).read8 (address p.dst j) = head.read8 (address p.dst j) := by
    rw [headWord]
    unfold Memory.read8
    rw [storeOther _ _ _ _ (apart j hj)]
  have read0 : (headerMem p m).read8 p.dst = 2#8 := by
    have rr := wr 0 (by decide)
    rw [address_zero] at rr
    rw [rr]
    have distinct : p.dst ≠ address p.dst 1 := by
      simpa [address_zero] using da 0 1 (by decide) (by decide) (by decide)
    have distinct' : p.dst ≠ address p.dst 2 := by
      simpa [address_zero] using da 0 2 (by decide) (by decide) (by decide)
    by_cases hp : p.pad = true <;> simp [head, tag, base, hp, readByteWrite, distinct, distinct']
  have read1 : (headerMem p m).read8 (address p.dst 1) = v := by
    rw [wr 1 (by decide)]
    simp [head, readByteWrite]
  have read2 (pad : p.pad = true) : (headerMem p m).read8 (address p.dst 2) = 0#8 := by
    rw [wr 2 (by decide)]
    simp [head, tag, pad, readByteWrite, da 2 1 (by decide) (by decide) (by decide)]
  have a1 : p.dst + 1#64 = address p.dst 1 := rfl
  have a2 : address p.dst 1 + 1#64 = address p.dst 2 := by
    exact address_next p.dst 1
  by_cases hp : p.pad = true
  · simp [Public.prefixSize, hp, slice, read0, a1, a2, read1, read2 hp, v] <;> first | rfl | constructor <;> rfl
  · simp [Public.prefixSize, hp, slice, read0, a1, read1, v] <;> rfl

theorem slice_append (m : Address → BitVec 8) (a : Address) (i j : Nat) :
    slice m a (i + j) = slice m a i ++ slice m (address a i) j := by
  induction i generalizing a with
  | zero => simp [slice, address_zero]
  | succ i ih =>
    rw [Nat.succ_add, slice, slice, ih, List.cons_append]
    rw [show a + (1 : Address) = address a 1 from rfl, address_add, Nat.add_comm 1]

theorem copyBytes {profile} (p : Public) (g : EntryGeometry profile p) (m : Memory)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    slice (copyMem p m n).read8 p.dst (p.prefixSize + n) =
      [2, UInt8.ofNat (contentSize p)] ++ (if p.pad then [0] else []) ++
      slice m.read8 (address p.src p.skip) n := by
  rw [slice_append]
  have h₁ : slice (copyMem p m n).read8 p.dst p.prefixSize =
      slice (headerMem p m).read8 p.dst p.prefixSize :=
    slice_ext _ _ _ _ (fun i hi => copyHeader p g m n hn i hi)
  have h₂ : slice (copyMem p m n).read8 (address p.dst p.prefixSize) n =
      slice m.read8 (address p.src p.skip) n := by
    have move (base₁ base₂ : Address) (i : Nat)
        (rel : ∀ j < i, (copyMem p m n).read8 (address base₁ j) = m.read8 (address base₂ j)) :
        slice (copyMem p m n).read8 base₁ i = slice m.read8 base₂ i := by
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
    rw [address_add, address_add]
    exact copyPayload p g m n hn i hi
  rw [h₁, h₂, headerBytes p g]

end Quic.DerIntPut.ARM64
