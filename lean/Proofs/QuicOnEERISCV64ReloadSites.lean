import Proofs.QuicOnEERISCV64DecodeWord

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.OnEE.Registered
private abbrev cr : BitVec 3 → cregidx := .Cregidx

theorem check76 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 76).run s = .ok (.BTYPE (264,rr 0,rr 10,.BNE)) s := by
  change (encdec_backwards 0x10051463).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem check148 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 148).run s = .ok (.C_BNEZ (96,cr 2)) s := by
  change (encdec_compressed_backwards 0xe161).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem check204 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 204).run s = .ok (.C_BNEZ (68,cr 2)) s := by
  change (encdec_compressed_backwards 0xe541).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

def cursorOffset : Field → Nat
  | .block => 80
  | .tag => 150
  | .length => 206

theorem reload0 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 0)).run s = .ok (.C_LDSP (17,rr 10)) s := by
  have raw : (decodeAt (cursorOffset k + 0)).run s = (encdec_compressed_backwards 0x652a).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem reload2 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 2)).run s = .ok (.C_ADDI (2,rr 10)) s := by
  have raw : (decodeAt (cursorOffset k + 2)).run s = (encdec_compressed_backwards 0x0509).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem reload4 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (cursorOffset k + 4)).run s = .ok (.C_LDSP (16,rr 11)) s := by
  have raw : (decodeAt (cursorOffset k + 4)).run s = (encdec_compressed_backwards 0x658a).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.OnEE.RISCV64
