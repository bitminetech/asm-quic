import Proofs.QuicV2RISCV64Path

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}
open Quic.Vget.RISCV64 (Fetched expectedTrace Context available selectedWidth observeAt)

theorem leafBound (k : Public) (p c n : Address) (w : Nat) (h : w ≤ 8) :
    (leafTrace k p c n w).length ≤ 67 := by
  have choices : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
  by_cases z : n = 0#64 <;> by_cases f : w ≤ n.toNat <;>
    simp [leafTrace,Quic.Vget.path,z,f] <;>
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [List.range_succ]

theorem copyLength (k : Public) (i n : Nat) : (copyEvents k i n).length = 6*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [copyEvents,List.length_append,ih]
    change 6+6*n = _
    omega


theorem bound (k : Public) (fst : k.first ≤ 8) (snd : k.second ≤ 8) : (plan k).length ≤ 288 := by
  have first := leafBound k k.wire k.count k.extent _ fst
  have second := leafBound k (cell k 112) (cell k 120) (count k) _ snd
  have clip : clipped k ≤ 8 := Nat.min_le_left ..
  have setup : (setupRows k).length ≤ 8 := by unfold setupRows; split <;> simp
  unfold plan bodyPlan restPlan
  repeat' first | split
  all_goals simp only [firstPlan,secondPlan,List.length_append,copyLength,List.length_map,
    beginRows,dispatchRows,callRows,goodRows,badRows,startRows,endRows,List.length_range,
    List.length_cons,List.length_nil] <;> omega

end Quic.V2.RISCV64
