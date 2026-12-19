import Expected.QuicOnLossTimerPeriodTrace

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)

variable {ret : Address} {e : PTOPeriodUncapped.Event} {xs ys : List PTOPeriodUncapped.Event}

theorem beforeNil : BeforeReturn ret [] := by simp [BeforeReturn]

theorem beforeCons : BeforeReturn ret (e::xs) ↔ e.1 ≠ ret ∧ BeforeReturn ret xs := by
  simp [BeforeReturn]

theorem beforeAppend : BeforeReturn ret (xs ++ ys) ↔ BeforeReturn ret xs ∧ BeforeReturn ret ys := by
  simp only [BeforeReturn,List.mem_append]
  grind

theorem beforeIf (p : Prop) [Decidable p] :
    BeforeReturn ret (if p then xs else ys) ↔
    (if p then BeforeReturn ret xs else BeforeReturn ret ys) := by split <;> rfl

theorem beforeMapIf (p : Prop) [Decidable p] (xs ys : List Nat) (f : Nat → PTOPeriodUncapped.Event) :
    (if p then xs else ys).map f = if p then xs.map f else ys.map f := by split <;> rfl

theorem beforeOffset (base x y : Address) :
    (base + x ≠ base + y) ↔ x ≠ y := by
  constructor <;> intro neq eq
  · exact neq (by rw [eq])
  · exact neq (by bv_omega)

end Quic.OnLossTimer.Registered
