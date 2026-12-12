import Std.Tactic.BVDecide
import Proofs.QuicLowSReference

namespace Quic.LowS

open EthLib.Cryptography.Secp256k1 (Fn)

structure Limbs where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  d : BitVec 64

def Limbs.value (v : Limbs) : Nat :=
  2^192 * v.a.toNat + 2^128 * v.b.toNat + 2^64 * v.c.toNat + v.d.toNat

def Limbs.zero (v : Limbs) : Bool := (v.a ||| v.b ||| v.c ||| v.d) == 0

def half : Limbs := ⟨0x7fffffffffffffff, 0xffffffffffffffff, 0x5d576e7357a4501d, 0xdfe92f46681b20a0⟩

def order : Limbs := ⟨0xffffffffffffffff, 0xfffffffffffffffe, 0xbaaedce6af48a03b, 0xbfd25e8cd0364141⟩

theorem half_value : half.value = Fn.modulus / 2 := by decide +kernel

theorem order_value : order.value = Fn.modulus := by decide +kernel

private theorem orZero (a b c d : BitVec 64) :
    ((a ||| b ||| c ||| d) == 0) = true ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp [BitVec.or_eq_zero_iff, and_assoc]

theorem zero_iff (v : Limbs) : v.zero = true ↔ v.value = 0 := by
  rw [Limbs.zero, orZero]
  simp only [← BitVec.toNat_inj]
  change v.a.toNat = 0 ∧ v.b.toNat = 0 ∧ v.c.toNat = 0 ∧ v.d.toNat = 0 ↔ _
  unfold Limbs.value
  omega

def Limbs.le (u v : Limbs) : Bool :=
  if u.a < v.a then true
  else if v.a < u.a then false
  else if u.b < v.b then true
  else if v.b < u.b then false
  else if u.c < v.c then true
  else if v.c < u.c then false
  else u.d.ule v.d

theorem le_iff (u v : Limbs) : u.le v = true ↔ u.value ≤ v.value := by
  have ua := u.a.isLt
  have ub := u.b.isLt
  have uc := u.c.isLt
  have ud := u.d.isLt
  have va := v.a.isLt
  have vb := v.b.isLt
  have vc := v.c.isLt
  have vd := v.d.isLt
  unfold Limbs.le Limbs.value
  simp only [BitVec.lt_def]
  repeat first | split | (simp only [Bool.false_eq_true, true_iff, false_iff, BitVec.ule_iff_toNat_le]; omega)

def borrow (x y : BitVec 64) (b : Bool) : Bool :=
  decide (x.toNat < y.toNat + b.toNat)

def diff (x y : BitVec 64) (b : Bool) : BitVec 64 :=
  x - y - BitVec.ofNat 64 b.toNat

def Limbs.subtract (o s : Limbs) : Bool × Limbs :=
  let dBorrow := borrow o.d s.d false
  let cBorrow := borrow o.c s.c dBorrow
  let bBorrow := borrow o.b s.b cBorrow
  (borrow o.a s.a bBorrow,
  ⟨diff o.a s.a bBorrow, diff o.b s.b cBorrow, diff o.c s.c dBorrow, diff o.d s.d false⟩)

theorem diff_identity (x y : BitVec 64) (b : Bool) :
    (diff x y b).toNat + y.toNat + b.toNat = x.toNat + 2^64 * (borrow x y b).toNat := by
  have hx := x.isLt
  have hy := y.isLt
  unfold borrow diff
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true]
  · by_cases h : x.toNat < y.toNat
    · simp only [Nat.add_zero, h, decide_true, Bool.toNat_true]
      omega
    · simp only [Nat.add_zero, h, decide_false, Bool.toNat_false]
      omega
  · by_cases h : x.toNat < y.toNat + 1
    · simp only [h, decide_true, Bool.toNat_true]
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      omega

theorem subtract_identity (o s : Limbs) :
    let (b, d) := o.subtract s
    d.value + s.value = o.value + 2^256 * b.toNat := by
  have hd := diff_identity o.d s.d false
  have hc := diff_identity o.c s.c (borrow o.d s.d false)
  have hb := diff_identity o.b s.b (borrow o.c s.c (borrow o.d s.d false))
  have ha := diff_identity o.a s.a (borrow o.b s.b (borrow o.c s.c (borrow o.d s.d false)))
  simp only [Bool.toNat_false] at hd
  simp only [Limbs.subtract, Limbs.value]
  omega

theorem value_lt (v : Limbs) : v.value < 2^256 := by
  have a := v.a.isLt
  have b := v.b.isLt
  have c := v.c.isLt
  have d := v.d.isLt
  unfold Limbs.value
  omega

theorem subtract_borrow (o s : Limbs) :
    (o.subtract s).1 = true ↔ o.value < s.value := by
  have eq := subtract_identity o s
  have lt := value_lt (o.subtract s).2
  change (o.subtract s).2.value + s.value =
    o.value + 2^256 * (o.subtract s).1.toNat at eq
  cases h : (o.subtract s).1 <;> simp only [h, Bool.toNat_false, Bool.toNat_true] at eq ⊢
  · constructor
    · intro impossible
      contradiction
    · intro impossible
      omega
  · constructor
    · intro _
      omega
    · intro _
      trivial

theorem subtract_no_borrow (o s : Limbs) (h : (o.subtract s).1 = false) :
    (o.subtract s).2.value = o.value - s.value := by
  have eq := subtract_identity o s
  change (o.subtract s).2.value + s.value =
    o.value + 2^256 * (o.subtract s).1.toNat at eq
  simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at eq
  omega

theorem subtract_equal (o s : Limbs) (h : (o.subtract s).1 = false) :
    (o.subtract s).2.zero = true ↔ o.value = s.value := by
  have eq := subtract_identity o s
  change (o.subtract s).2.value + s.value =
    o.value + 2^256 * (o.subtract s).1.toNat at eq
  simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at eq
  rw [zero_iff]
  omega

/-- Arithmetic computed by the x86-64 and ARM64 limb sequences. -/
def limbResult (s : Limbs) : Option Limbs :=
  if s.zero then none
  else if s.le half then some s
  else
    let (underflow, result) := order.subtract s
    if underflow || result.zero then none else some result

theorem limbResult_correct (s : Limbs) :
    (limbResult s).map Limbs.value = required s.value := by
  unfold limbResult required
  by_cases zero : s.zero = true
  · simp [zero, (zero_iff s).1 zero]
  · have nonzero : s.value ≠ 0 := fun h => zero ((zero_iff s).2 h)
    simp only [zero, Bool.false_eq_true, ↓reduceIte, nonzero, false_or]
    by_cases low : s.le half = true
    · have within := (le_iff s half).1 low
      rw [half_value] at within
      have npos : 0 < Fn.modulus := by decide +kernel
      have below : ¬ Fn.modulus ≤ s.value := by omega
      simp [low, within, below]
    · have high : ¬ s.value ≤ Fn.modulus / 2 := by
        intro h
        exact low ((le_iff s half).2 (half_value ▸ h))
      simp only [low, ↓reduceIte, high]
      by_cases underflow : (order.subtract s).1 = true
      · have above := (subtract_borrow order s).1 underflow
        rw [order_value] at above
        simp [underflow, show Fn.modulus ≤ s.value by omega]
      · have noBorrow : (order.subtract s).1 = false := Bool.eq_false_iff.mpr underflow
        have equal := subtract_equal order s noBorrow
        rw [order_value] at equal
        have notAbove : ¬ Fn.modulus < s.value := by
          intro above
          exact underflow ((subtract_borrow order s).2 (order_value ▸ above))
        by_cases z : (order.subtract s).2.zero = true
        · simp [noBorrow, z, (equal.1 z)]
        · have dz : (order.subtract s).2.zero = false := Bool.eq_false_iff.mpr z
          have below : ¬ Fn.modulus ≤ s.value := by
            have ne : Fn.modulus ≠ s.value := fun e => z (equal.2 e)
            omega
          simp [noBorrow, dz, below, subtract_no_borrow order s noBorrow, order_value]

theorem value_injective {x y : Limbs} (same : x.value = y.value) : x = y := by
  have xa := x.a.isLt
  have xb := x.b.isLt
  have xc := x.c.isLt
  have xd := x.d.isLt
  have ya := y.a.isLt
  have yb := y.b.isLt
  have yc := y.c.isLt
  have yd := y.d.isLt
  unfold Limbs.value at same
  have a : x.a = y.a := BitVec.eq_of_toNat_eq (by omega)
  have b : x.b = y.b := BitVec.eq_of_toNat_eq (by omega)
  have c : x.c = y.c := BitVec.eq_of_toNat_eq (by omega)
  have d : x.d = y.d := BitVec.eq_of_toNat_eq (by omega)
  cases x
  cases y
  simp_all

end Quic.LowS
