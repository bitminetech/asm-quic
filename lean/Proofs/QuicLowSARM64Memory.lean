import Proofs.QuicLowSARM64Control

set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.ARM64
open Arm64
open Quic.Baseline (Address)
open EthLib.Base.ByteOrder

private theorem reverseWord (m : Memory) (p : Address) :
    rev64 (m.read64 p) = wordBE m.read8 p := by
  simp only [Memory.read64, wordBE, address, BitVec.add_zero]
  generalize m.read8 p = b0
  generalize m.read8 (p + 1#64) = b1
  generalize m.read8 (p + 2#64) = b2
  generalize m.read8 (p + 3#64) = b3
  generalize m.read8 (p + 4#64) = b4
  generalize m.read8 (p + 5#64) = b5
  generalize m.read8 (p + 6#64) = b6
  generalize m.read8 (p + 7#64) = b7
  unfold rev64
  bv_normalize

theorem readLimbsValue (m : Memory) (p : Address) :
    (readLimbs m p).value = ofBE (snapshot m.read8 p).toList := by
  unfold readLimbs
  rw [reverseWord, reverseWord, reverseWord, reverseWord]
  exact limbSnapshot _ _

private theorem revRev (x : Word) : rev64 (rev64 x) = x := by
  unfold rev64
  bv_normalize

private theorem readWritten (m : Memory) (p v : Word) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  bv_normalize

private theorem readOther (m : Memory) (p : Address) (i j : Nat) (v : Word)
    (iSmall : i + 8 ≤ 32) (jSmall : j + 8 ≤ 32)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
    (m.write64 (address p i) v).read64 (address p j) = m.read64 (address p j) := by
  have one (k : Nat) (hk : k < 8) :
      (m.write64 (address p i) v).read8 (address (address p j) k) =
        m.read8 (address (address p j) k) := by
    unfold Memory.read8
    rw [storeOther]
    intro l hl eq
    have offsets : j + k = i + l := by
      have off : BitVec.ofNat 64 (j + k) = BitVec.ofNat 64 (i + l) := by
        unfold address at eq
        simp only [BitVec.ofNat_add] at *
        bv_omega
      have x := congrArg BitVec.toNat off
      simp only [BitVec.toNat_ofNat] at x
      omega
    omega
  have h0 := one 0 (by decide)
  have h1 := one 1 (by decide)
  have h2 := one 2 (by decide)
  have h3 := one 3 (by decide)
  have h4 := one 4 (by decide)
  have h5 := one 5 (by decide)
  have h6 := one 6 (by decide)
  have h7 := one 7 (by decide)
  simp only [address] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64, address, h0, h1, h2, h3, h4, h5, h6, h7]

theorem commitRead (m : Memory) (p : Address) (v : Limbs) :
    readLimbs (commitMemory m p v) p = v := by
  have w (m : Memory) (i j : Nat) (w : Word) (a : i + 8 ≤ 32) (b : j + 8 ≤ 32)
      (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
      (m.write64 (p + BitVec.ofNat 64 i) w).read64 (p + BitVec.ofNat 64 j) =
        m.read64 (p + BitVec.ofNat 64 j) :=
    readOther m p i j w a b apart
  have a0 (m : Memory) (i : Nat) (w : Word) (a : i + 8 ≤ 32) (other : 8 ≤ i) :
      (m.write64 (p + BitVec.ofNat 64 i) w).read64 p = m.read64 p := by
    simpa [address] using readOther m p i 0 w a (by decide) (Or.inr other)
  have h0 : (commitMemory m p v).read64 p = rev64 v.a := by
    unfold commitMemory
    rw [a0 _ 24 _ (by decide) (by decide), a0 _ 16 _ (by decide) (by decide),
      a0 _ 8 _ (by decide) (by decide), readWritten]
  have h8 : (commitMemory m p v).read64 (p + 8#64) = rev64 v.b := by
    unfold commitMemory
    rw [w _ 24 8 _ (by decide) (by decide) (by decide),
      w _ 16 8 _ (by decide) (by decide) (by decide), readWritten]
  have h16 : (commitMemory m p v).read64 (p + 16#64) = rev64 v.c := by
    unfold commitMemory
    rw [w _ 24 16 _ (by decide) (by decide) (by decide), readWritten]
  have h24 : (commitMemory m p v).read64 (p + 24#64) = rev64 v.d := by
    unfold commitMemory
    rw [readWritten]
  simp only [readLimbs, h0, h8, h16, h24, revRev]

theorem commitBytes (m : Memory) (p : Address) (v : Limbs) :
    snapshot (commitMemory m p v).read8 p = toBE 32 v.value := by
  conv => lhs; rw [← encode_decode (snapshot (commitMemory m p v).read8 p)]
  rw [← readLimbsValue, commitRead]

end Quic.LowS.ARM64
