import Proofs.QuicLowSRISCV64Decode
import Proofs.QuicLowSBytes

namespace Quic.LowS.RISCV64
open EthLib.Base.ByteOrder
open EthLib.Cryptography.Secp256k1 (Fn)

def initialHalf : Nat := ofBE (halfBytes.map UInt8.ofBitVec)
def initialOrder : Nat := ofBE (orderBytes.map UInt8.ofBitVec)

theorem halfTable_value : initialHalf = Fn.modulus / 2 := by decide +kernel
theorem orderTable_value : initialOrder = Fn.modulus := by decide +kernel

def byteDiff (x y : BitVec 8) (incoming : Bool) : BitVec 64 :=
  x.setWidth 64 - y.setWidth 64 - BitVec.ofNat 64 incoming.toNat

def byteBorrow (x y : BitVec 8) (incoming : Bool) : Bool :=
  decide (x.toNat < y.toNat + incoming.toNat)

private theorem widerByte (x : BitVec 8) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem byteBorrow_wider (x y : BitVec 8) (incoming : Bool) :
    borrow (x.setWidth 64) (y.setWidth 64) incoming = byteBorrow x y incoming := by
  simp only [borrow, byteBorrow, widerByte]

private theorem byteDiff_balance (x y : BitVec 8) (incoming : Bool) :
    (byteDiff x y incoming).toNat + y.toNat + incoming.toNat =
      x.toNat + 2^64 * (byteBorrow x y incoming).toNat := by
  have h := diff_identity (x.setWidth 64) (y.setWidth 64) incoming
  simpa only [← show byteDiff x y incoming = diff (x.setWidth 64) (y.setWidth 64) incoming from rfl,
    widerByte, byteBorrow_wider] using h

theorem byteBorrow_sign (x y : BitVec 8) (incoming : Bool) :
    (byteDiff x y incoming).slt 0 = byteBorrow x y incoming := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  have hy := y.isLt
  have hc : incoming.toNat ≤ 1 := by cases incoming <;> decide
  have h := byteDiff_balance x y incoming
  have upper := (byteDiff x y incoming).isLt
  cases b : byteBorrow x y incoming <;> simp [b] at h ⊢ <;> split <;> omega

theorem byteDiff_identity (x y : BitVec 8) (incoming : Bool) :
    ((byteDiff x y incoming).setWidth 8).toNat + y.toNat + incoming.toNat =
      x.toNat + 256 * (byteBorrow x y incoming).toNat := by
  rw [BitVec.toNat_setWidth]
  have hx := x.isLt
  have hy := y.isLt
  have hc : incoming.toNat ≤ 1 := by cases incoming <;> decide
  have h := byteDiff_balance x y incoming
  have upper := (byteDiff x y incoming).isLt
  cases b : byteBorrow x y incoming <;> simp [b] at h ⊢ <;> omega

theorem ofBE_cons (b : UInt8) (bytes : List UInt8) :
    ofBE (b :: bytes) = b.toNat * 256^bytes.length + ofBE bytes := by
  rw [ofBE_eq_foldl]
  simp only [List.foldl_cons]
  rw [foldl_ofBE]
  simp [Nat.mul_comm]

def compareBytes : List UInt8 → List UInt8 → Ordering
  | a :: rest, b :: tail =>
    if a.toNat < b.toNat then .lt else if b.toNat < a.toNat then .gt else compareBytes rest tail
  | _, _ => .eq

theorem compareBytes_correct {xs ys : List UInt8} (length : xs.length = ys.length) :
    compareBytes xs ys = compare (ofBE xs) (ofBE ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [compareBytes]
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      have len : xs.length = ys.length := Nat.add_right_cancel length
      rw [ofBE_cons, ofBE_cons, ← len]
      have p := ofBE_lt xs
      have q := ofBE_lt ys
      rw [← len] at q
      unfold compareBytes
      by_cases h : x.toNat < y.toNat
      · have diff : x.toNat * 256^xs.length + ofBE xs < y.toNat * 256^xs.length + ofBE ys := by
          have more := Nat.mul_le_mul_right (256^xs.length) (show x.toNat + 1 ≤ y.toNat by omega)
          rw [Nat.add_mul, Nat.one_mul] at more
          omega
        simp [h, Nat.compare_eq_lt.mpr diff]
      · by_cases h' : y.toNat < x.toNat
        · have diff : y.toNat * 256^xs.length + ofBE ys < x.toNat * 256^xs.length + ofBE xs := by
            have more := Nat.mul_le_mul_right (256^xs.length) (show y.toNat + 1 ≤ x.toNat by omega)
            rw [Nat.add_mul, Nat.one_mul] at more
            omega
          simp [h, h', Nat.compare_eq_gt.mpr diff]
        · have same : x.toNat = y.toNat := by omega
          rw [if_neg h, if_neg h', ih len, same]
          by_cases less : ofBE xs < ofBE ys
          · rw [Nat.compare_eq_lt.mpr less, Nat.compare_eq_lt.mpr (by omega)]
          · by_cases greater : ofBE ys < ofBE xs
            · rw [Nat.compare_eq_gt.mpr greater, Nat.compare_eq_gt.mpr (by omega)]
            · have equal : ofBE xs = ofBE ys := by omega
              simp [equal]


end Quic.LowS.RISCV64
