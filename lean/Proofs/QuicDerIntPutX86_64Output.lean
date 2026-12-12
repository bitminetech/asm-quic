import Proofs.QuicDerIntPutX86_64Copy

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address Region)

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- A quadword written at `a` reads back at `a`. -/
private theorem readWordWrite (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]

theorem copyLength {profile} (p : Public) (g : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    (copyMem p m n).readSize .q p.written = BitVec.ofNat 64 (contentSize p + 2) := by
  induction n with
  | zero => rw [copyMem, headerMem, readWordWrite]
  | succ n ih =>
    rw [copyMem, ← ih (by omega)]
    apply agreeReadN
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

theorem copyHeader {profile} (p : Public) (g : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) (j : Nat) (hj : j < p.prefixSize) :
    (copyMem p m n).read (address p.dst j) = (headerMem p m).read (address p.dst j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyMem, readByteWrite, if_neg (distinctDst g (by omega) (by omega) (by omega))]
    exact ih (by omega)

theorem copyPayload {profile} (p : Public) (g : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) (j : Nat) (hj : j < n) :
    (copyMem p m n).read (address p.dst (p.prefixSize + j)) =
      m.read (address p.src (p.skip + j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases endAt : j = n
    · subst j
      simp [copyMem, readByteWrite] <;> bv_omega
    · rw [copyMem, readByteWrite, if_neg (distinctDst g (by omega) (by omega) (by omega))]
      exact ih (by omega) (by omega)

theorem headerBytes {profile} (p : Public) (g : EntryGeometry profile p) (m : Mem) :
    slice (headerMem p m).read p.dst p.prefixSize =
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
  let head := lengthMem p m
  have headWord : headerMem p m = head.writeSize .q p.written n := rfl
  have wr (j : Nat) (hj : j < 3) :
      (headerMem p m).read (address p.dst j) = head.read (address p.dst j) := by
    rw [headWord]
    exact storeOther _ _ _ _ 8 (apart j hj)
  have read0 : (headerMem p m).read p.dst = 2#8 := by
    have rr := wr 0 (by decide)
    rw [address_zero] at rr
    rw [rr]
    have distinct : p.dst ≠ address p.dst 1 := by
      simpa [address_zero] using da 0 1 (by decide) (by decide) (by decide)
    have distinct' : p.dst ≠ address p.dst 2 := by
      simpa [address_zero] using da 0 2 (by decide) (by decide) (by decide)
    by_cases hp : p.pad = true <;> simp [head, lengthMem, padMem, tagMem, hp, readByteWrite, distinct, distinct']
  have read1 : (headerMem p m).read (address p.dst 1) = v := by
    rw [wr 1 (by decide)]
    simp [head, lengthMem, readByteWrite, v] <;> rfl
  have read2 (pad : p.pad = true) : (headerMem p m).read (address p.dst 2) = 0#8 := by
    rw [wr 2 (by decide)]
    simp [head, lengthMem, padMem, tagMem, pad, readByteWrite, da 2 1 (by decide) (by decide) (by decide)]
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

theorem copyBytes {profile} (p : Public) (g : EntryGeometry profile p) (m : Mem)
    (n : Nat) (hn : p.prefixSize + n ≤ 35) :
    slice (copyMem p m n).read p.dst (p.prefixSize + n) =
      [2, UInt8.ofNat (contentSize p)] ++ (if p.pad then [0] else []) ++
      slice m.read (address p.src p.skip) n := by
  rw [slice_append]
  have h₁ : slice (copyMem p m n).read p.dst p.prefixSize =
      slice (headerMem p m).read p.dst p.prefixSize :=
    slice_ext _ _ _ _ (fun i hi => copyHeader p g m n hn i hi)
  have h₂ : slice (copyMem p m n).read (address p.dst p.prefixSize) n =
      slice m.read (address p.src p.skip) n := by
    have move (base₁ base₂ : Address) (i : Nat)
        (rel : ∀ j < i, (copyMem p m n).read (address base₁ j) = m.read (address base₂ j)) :
        slice (copyMem p m n).read base₁ i = slice m.read base₂ i := by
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

end Quic.DerIntPut.X86_64
