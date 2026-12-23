import Reference.QuicInitialKeys
import Proofs.QuicInitialDeriveReference

namespace Quic.InitialKeys

theorem valid {n : Nat} (h : n ≤ 20) (data : List UInt8) :
    reference n data = (0,Quic.InitialDerive.reference (data.take n)) :=
  if_pos h

theorem invalid {n : Nat} (h : 20 < n) (data : List UInt8) :
    reference n data = (2,[]) :=
  if_neg (Nat.not_le.mpr h)

theorem size (n : Nat) (data : List UInt8) :
    (reference n data).2.length = if n ≤ 20 then 96 else 0 := by
  by_cases h : n ≤ 20
  · rw [valid h,if_pos h]
    exact Quic.InitialDerive.size _
  · rw [invalid (Nat.lt_of_not_ge h),if_neg h]
    rfl

#print axioms size
end Quic.InitialKeys
