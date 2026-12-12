import Proofs.QuicLowSX86_64Arithmetic
import Proofs.QuicLowSX86_64Walk

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)
open EthLib.Base.ByteOrder

syntax "eachBit" : tactic
macro_rules
| `(tactic| eachBit) =>
  `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    have all : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨ bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 ∨ bit = 8 ∨ bit = 9 ∨ bit = 10 ∨ bit = 11 ∨ bit = 12 ∨ bit = 13 ∨ bit = 14 ∨ bit = 15 ∨ bit = 16 ∨ bit = 17 ∨ bit = 18 ∨ bit = 19 ∨ bit = 20 ∨ bit = 21 ∨ bit = 22 ∨ bit = 23 ∨ bit = 24 ∨ bit = 25 ∨ bit = 26 ∨ bit = 27 ∨ bit = 28 ∨ bit = 29 ∨ bit = 30 ∨ bit = 31 ∨ bit = 32 ∨ bit = 33 ∨ bit = 34 ∨ bit = 35 ∨ bit = 36 ∨ bit = 37 ∨ bit = 38 ∨ bit = 39 ∨ bit = 40 ∨ bit = 41 ∨ bit = 42 ∨ bit = 43 ∨ bit = 44 ∨ bit = 45 ∨ bit = 46 ∨ bit = 47 ∨ bit = 48 ∨ bit = 49 ∨ bit = 50 ∨ bit = 51 ∨ bit = 52 ∨ bit = 53 ∨ bit = 54 ∨ bit = 55 ∨ bit = 56 ∨ bit = 57 ∨ bit = 58 ∨ bit = 59 ∨ bit = 60 ∨ bit = 61 ∨ bit = 62 ∨ bit = 63 := by omega
    rcases all with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
    all_goals subst bit
  ))

private theorem byteSwap (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Value.bswap .q (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
  have rows : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [Value.bswap, Value.byteRev, Value.trunc, Size.bytes, Size.mask, rows]
  eachBit <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat] <;>
    first | rfl | (repeat rw [BitVec.getElem_append]; simp)

theorem reverseWord (m : Mem) (p : Address) :
    Value.bswap .q (m.readSize .q p) = wordBE m.read p := by
  have readBytes : m.readSize .q p =
      m.read (p + 7#64) ++ m.read (p + 6#64) ++ m.read (p + 5#64) ++ m.read (p + 4#64) ++
      m.read (p + 3#64) ++ m.read (p + 2#64) ++ m.read (p + 1#64) ++ m.read p := by
    simp only [Mem.readSize, Size.bytes, Mem.readN, BitVec.add_assoc, BitVec.reduceAdd]
    generalize m.read p = b0
    generalize m.read (p + 1#64) = b1
    generalize m.read (p + 2#64) = b2
    generalize m.read (p + 3#64) = b3
    generalize m.read (p + 4#64) = b4
    generalize m.read (p + 5#64) = b5
    generalize m.read (p + 6#64) = b6
    generalize m.read (p + 7#64) = b7
    eachBit <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat] <;>
    first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  rw [readBytes, byteSwap]
  rfl

def readLimbs (m : Mem) (p : Address) : Limbs :=
  ⟨Value.bswap .q (m.readSize .q p), Value.bswap .q (m.readSize .q (address p 8)),
   Value.bswap .q (m.readSize .q (address p 16)), Value.bswap .q (m.readSize .q (address p 24))⟩

theorem readLimbsValue (m : Mem) (p : Address) :
    (readLimbs m p).value = ofBE (snapshot m.read p).toList := by
  unfold readLimbs
  rw [reverseWord, reverseWord, reverseWord, reverseWord]
  exact limbSnapshot _ _

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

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

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


private theorem splitWord (v : Address) :
    v = v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
        v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 := by
  bv_normalize

private theorem bswapTwice (v : Address) :
    Value.bswap .q (Value.bswap .q v) = v := by
  conv => lhs; arg 2; arg 2; rw [splitWord v]
  rw [byteSwap, byteSwap]
  exact (splitWord v).symm

def commitMemory (m : Mem) (p : Address) (v : Limbs) : Mem :=
  let a := m.writeSize .q p (Value.bswap .q v.a)
  let b := a.writeSize .q (address p 8) (Value.bswap .q v.b)
  let c := b.writeSize .q (address p 16) (Value.bswap .q v.c)
  c.writeSize .q (address p 24) (Value.bswap .q v.d)

private theorem readOther (m : Mem) (p : Address) (i j : Nat) (v : Address)
    (iSmall : i + 8 ≤ 32) (jSmall : j + 8 ≤ 32)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
    (m.writeSize .q (address p i) v).readSize .q (address p j) = m.readSize .q (address p j) := by
  apply Mem.readN_congr
  intro k hk
  change k < 8 at hk
  apply memoryOther
  intro l hl eq
  change l < 8 at hl
  have offsets : j + k = i + l := by
    have off : BitVec.ofNat 64 (j + k) = BitVec.ofNat 64 (i + l) := by
      unfold address at eq
      simp only [BitVec.ofNat_add] at *
      bv_omega
    have x := congrArg BitVec.toNat off
    simp only [BitVec.toNat_ofNat] at x
    omega
  omega

theorem commitRead (m : Mem) (p : Address) (v : Limbs) :
    readLimbs (commitMemory m p v) p = v := by
  have w (m : Mem) (i j : Nat) (w : Address) (a : i + 8 ≤ 32) (b : j + 8 ≤ 32)
      (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
      (m.writeSize .q (p + BitVec.ofNat 64 i) w).readSize .q (p + BitVec.ofNat 64 j) =
        m.readSize .q (p + BitVec.ofNat 64 j) :=
    readOther m p i j w a b apart
  have a0 (m : Mem) (i : Nat) (w : Address) (a : i + 8 ≤ 32) (other : 8 ≤ i) :
      (m.writeSize .q (p + BitVec.ofNat 64 i) w).readSize .q p = m.readSize .q p := by
    simpa [address] using readOther m p i 0 w a (by decide) (Or.inr other)
  have h0 : (commitMemory m p v).readSize .q p = Value.bswap .q v.a := by
    simp only [commitMemory, address]
    rw [a0 _ 24 _ (by decide) (by decide), a0 _ 16 _ (by decide) (by decide),
      a0 _ 8 _ (by decide) (by decide), roundtrip_readSize_writeSize_q]
  have h8 : (commitMemory m p v).readSize .q (p + 8#64) = Value.bswap .q v.b := by
    simp only [commitMemory, address]
    rw [w _ 24 8 _ (by decide) (by decide) (by decide),
      w _ 16 8 _ (by decide) (by decide) (by decide), roundtrip_readSize_writeSize_q]
  have h16 : (commitMemory m p v).readSize .q (p + 16#64) = Value.bswap .q v.c := by
    simp only [commitMemory, address]
    rw [w _ 24 16 _ (by decide) (by decide) (by decide), roundtrip_readSize_writeSize_q]
  have h24 : (commitMemory m p v).readSize .q (p + 24#64) = Value.bswap .q v.d := by
    simp only [commitMemory, address]
    rw [roundtrip_readSize_writeSize_q]
  simp only [readLimbs, address, h0, h8, h16, h24, bswapTwice]

theorem commitBytes (m : Mem) (p : Address) (v : Limbs) :
    snapshot (commitMemory m p v).read p = toBE 32 v.value := by
  conv => lhs; rw [← encode_decode (snapshot (commitMemory m p v).read p)]
  rw [← readLimbsValue, commitRead]

end Quic.LowS.X86_64
