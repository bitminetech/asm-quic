import Proofs.QuicCloseTimerRISCV64Prefix
import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordCode
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (saveState afterAllocation afterSave savePC saveRegister
  restoreRegister restoreValue)
open Quic.CloseTimer.RISCV64 (wordRegs)

theorem record_save_keep (s : RAMMachine) (pc sp : Address) (phys data : Nat → Address)
    (r : Register) (pcDiff : r ≠ .PC) (next : r ≠ .nextPC) (stack : r ≠ .x2) (i : Nat) :
    (saveState s pc sp phys data i).regs.get? r = s.regs.get? r := by
  induction i with
  | zero =>
    simp only [saveState,afterAllocation,read_put_other _ _ _ _ pcDiff,
      read_put_other _ _ _ _ stack,read_put_other _ _ _ _ next]
  | succ n ih =>
    simp only [saveState,afterSave,read_put_other _ _ _ _ pcDiff,
      read_put_other _ _ _ _ next,wordRegs,ih]

theorem RecordsStart.readSave (h : RecordsStart a s) (pc sp : Address) (phys : Nat → Address)
    (i : Fin 13) :
    let q := saveState s pc sp phys (recordSaved s) i.val
    let stage := put q .nextPC (savePC pc i.val + 2)
    (rX_bits (.Regidx (saveRegister i))).run stage = .ok (recordSaved s i.val) stage := by
  have v := h.original i
  have pcDiff : restoreRegister i ≠ .PC := by exact (show ∀ j : Fin 13, restoreRegister j ≠ .PC by decide) i
  have next : restoreRegister i ≠ .nextPC := by exact (show ∀ j : Fin 13, restoreRegister j ≠ .nextPC by decide) i
  have stack : restoreRegister i ≠ .x2 := by exact (show ∀ j : Fin 13, restoreRegister j ≠ .x2 by decide) i
  have atStage :
      (put (saveState s pc sp phys (recordSaved s) i.val) .nextPC (savePC pc i.val + 2)).regs.get?
        (restoreRegister i) = some (restoreValue i (recordSaved s i.val)) := by
    rw [read_put_other _ _ _ _ next,record_save_keep _ _ _ _ _ _ pcDiff next stack]
    exact v
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact xregRead _ 1 (by decide) _ atStage
  · exact xregRead _ 8 (by decide) _ atStage
  · exact xregRead _ 9 (by decide) _ atStage
  · exact xregRead _ 18 (by decide) _ atStage
  · exact xregRead _ 19 (by decide) _ atStage
  · exact xregRead _ 20 (by decide) _ atStage
  · exact xregRead _ 21 (by decide) _ atStage
  · exact xregRead _ 22 (by decide) _ atStage
  · exact xregRead _ 23 (by decide) _ atStage
  · exact xregRead _ 24 (by decide) _ atStage
  · exact xregRead _ 25 (by decide) _ atStage
  · exact xregRead _ 26 (by decide) _ atStage
  · exact xregRead _ 27 (by decide) _ atStage

end Quic.DiscardSpace.Machine.RISCV64
