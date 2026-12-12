import Proofs.QuicLowSRISCV64Run

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def Comparison.tableList : Comparison → List UInt8
  | .half => halfBytes.map UInt8.ofBitVec
  | .order => orderBytes.map UInt8.ofBitVec

theorem tableLength (c : Comparison) : c.tableList.length = 32 := by cases c <;> rfl

theorem tableAt (c : Comparison) (i : Nat) (hi : i < 32) :
    c.tableList[i]!.toBitVec = c.table i := by
  cases c
  · exact (show ∀ k : Fin 32, Comparison.half.tableList[k.val]!.toBitVec =
      Comparison.half.table k.val by decide +kernel) ⟨i, hi⟩
  · exact (show ∀ k : Fin 32, Comparison.order.tableList[k.val]!.toBitVec =
      Comparison.order.table k.val by decide +kernel) ⟨i, hi⟩

theorem compareResult_drop (p : Public) (c : Comparison) (remaining i : Nat)
    (sum : i + remaining = 32) :
    compareResult p c i remaining = compareBytes (p.bytes.toList.drop i) (c.tableList.drop i) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i = 32 := by omega
    have a : p.bytes.toList.drop 32 = [] := List.drop_eq_nil_iff.mpr (by simp)
    have b : c.tableList.drop 32 = [] := List.drop_eq_nil_iff.mpr (by simp [tableLength])
    simp [compareResult, compareBytes, hi, a, b]
  | succ rem ih =>
    have hi : i < 32 := by omega
    have px : i < p.bytes.toList.length := by simpa using hi
    have cx : i < c.tableList.length := by simpa [tableLength] using hi
    rw [List.drop_eq_getElem_cons px, List.drop_eq_getElem_cons cx]
    rw [compareResult, compareBytes, getElem!_pos p.bytes.toList i px, ← tableAt c i hi, getElem!_pos c.tableList i cx]
    have tail := ih (i + 1) (by omega)
    rw [tail]
    let x := (p.bytes.toList[i]'px).toNat
    let y := (c.tableList[i]'cx).toNat
    change (if decide (y < x) then Ordering.gt else if decide (x < y) then Ordering.lt else _) =
      (if x < y then Ordering.lt else if y < x then Ordering.gt else _)
    by_cases less : x < y
    · have ng : ¬ y < x := by omega
      simp [less, ng]
    · by_cases more : y < x <;> simp [less, more]

theorem compareResult_value (p : Public) (c : Comparison) :
    compareResult p c 0 32 = compare (EthLib.Base.ByteOrder.ofBE p.bytes.toList)
      (EthLib.Base.ByteOrder.ofBE c.tableList) := by
  rw [compareResult_drop p c 32 0 rfl]
  exact compareBytes_correct (by simp [tableLength])

theorem compareTrace_length (p : Public) (c : Comparison) (remaining i : Nat) :
    (compareTrace p c i remaining).length ≤
      1 + remaining * (match c with | .half => 10 | .order => 9) := by
  induction remaining generalizing i with
  | zero => simp [compareTrace]
  | succ rem ih =>
    have m := ih (i + 1)
    cases c <;> simp [compareTrace] <;> split <;> (try split) <;>
      simp [cmpEvents, cmpMore] at * <;> omega



end Quic.LowS.RISCV64
