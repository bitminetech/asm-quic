import Proofs.QuicRxLimitsRISCV64Scalar

set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 125

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

macro "unfold_rx_path" : tactic =>
  `(tactic| simp only [route, finalPath, finishCheck, creditPath, successTail, flowExit,
    finalExit, tail, wordOutcome, modifiedMachine, List.cons_append, List.nil_append])

private theorem scalar_add_comm (a b c : Word) : a - b + c = c + (a - b) := BitVec.add_comm _ _

private theorem oneLess : sign_extend (m := 64) (4095#12) = noFinal := by decide
private theorem immZero : sign_extend (m := 64) (0#12) = 0#64 := by decide
private theorem immThree : sign_extend (m := 64) (3#12) = 3#64 := by decide
private theorem immSix : sign_extend (m := 64) (6#12) = 6#64 := by decide
private theorem immEight : sign_extend (m := 64) (8#12) = 8#64 := by decide
private theorem immSeen : sign_extend (m := 64) (320#12) = 320#64 := by decide
private theorem immFinal : sign_extend (m := 64) (328#12) = 328#64 := by decide
private theorem immMax : sign_extend (m := 64) (336#12) = 336#64 := by decide
private theorem immPage : sign_extend (m := 64) (2047#12) = 2047#64 := by decide
private theorem immConnSeen : sign_extend (m := 64) (89#12) = 89#64 := by decide
private theorem immConnMax : sign_extend (m := 64) (81#12) = 81#64 := by decide
private theorem joinSeen (a : Word) : a + 2047#64 + 89#64 = a + 2136#64 := by bv_omega
private theorem joinMax (a : Word) : a + 2047#64 + 81#64 = a + 2128#64 := by bv_omega

private theorem shift_nonzero_rev (a : Word) :
    (0 ≠ logicalShift a (62#6)) = (4611686018427387904#64 ≤ a) := by
  rw [ne_comm, shift_nonzero]

private theorem shift_zero_rev (a : Word) :
    ((0#64) = logicalShift a (62#6)) = ¬ (4611686018427387904#64 ≤ a) := by
  apply propext
  by_cases h : 0#64 = logicalShift a (62#6)
  · exact iff_of_true h (fun over => (Eq.mpr (shift_nonzero_rev a) over) h)
  · have over : 4611686018427387904#64 ≤ a := Eq.mp (shift_nonzero_rev a) h
    exact iff_of_false h (fun no => no over)

macro "simplify_rx_plan" : tactic =>
  `(tactic| simp [Plan, along, scalarAt, row, Action.grant, Action.effect, readValue, regValue,
    RegReady, Ready, getSource, Gpr.get_next, Gpr.get_pc, Location.pointer, Arithmetic.apply,
    Decision.transportError, address, status, violatesFinal, exceedsEnd, regressed, advances, wrapped,
    wrappedTotal, delta, oneLess, immZero, immThree, immSix, immEight, immSeen, immFinal, immMax,
    immPage, immConnSeen, immConnMax, joinSeen, joinMax, noFinal_max, shift_nonzero_rev, shift_zero_rev,
    scalar_add_comm, read_put, patchUpdate, patchSetPCs, patchPut,
    -BitVec.not_le, -BitVec.not_lt, *])


end Quic.RxLimits.RISCV64
