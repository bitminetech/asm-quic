import Proofs.QuicActionRISCV64Walk

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem absent (s : RAMMachine) (r : Register) (h : s.regs.get? r = none) :
    (LeanRV64D.readReg r).run s = .error .Unreachable s := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM RAMMachine).run s = .ok s s := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem userMode {s t : RAMMachine} (agree : ControlsAgree s t)
    {status : Address} (ms : s.regs.get? .mstatus = some status)
    {mode : SATPMode} (init : (translationMode .User).run s = .ok mode s) :
    (translationMode .User).run t = .ok mode t := by
  have ms' := (agree .mstatus (by simp [ScratchRegister])).symm.trans ms
  have satp := agree .satp (by simp [ScratchRegister])
  have h : (_get_Mstatus_SXL status) = 0 ∨ (_get_Mstatus_SXL status) = 1 ∨
      (_get_Mstatus_SXL status) = 2 ∨ (_get_Mstatus_SXL status) = 3 := by bv_omega
  have a : architecture_bits_backwards 1 = pure .RV32 := rfl
  have b : architecture_bits_backwards 2 = pure .RV64 := rfl
  have ok (z : RAMMachine) :
      (LeanRV64D.assert (decide True) "sys/vmem.sail:255.25-255.26" : SailM Unit).run z = .ok () z := rfl
  rcases h with h | h | h | h <;>
    simp (config := {decide := true}) only [translationMode, architecture, run_bind, run_pure,
      run_read _ _ _ ms, run_read _ _ _ ms', h, a, b, ok, ↓reduceIte] at init ⊢
  all_goals try contradiction
  all_goals
    cases sat : s.regs.get? .satp with
    | none =>
      simp only [absent s _ sat] at init
      contradiction
    | some v =>
      have sat' := satp.symm.trans sat
      simp only [run_read _ _ _ sat, run_read _ _ _ sat', run_pure] at init ⊢
      split at init <;> rename_i eq
      · simp only [eq, run_pure]
        cases init
        rfl
      · contradiction

end Quic.Action.RISCV64
