import Proofs.QuicOnEERISCV64BeginScan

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

def guardOffset : Field → Nat
  | .block => 32
  | .tag => 104
  | .length => 160

def backwardsDisp : Field → BitVec 13
  | .block => 308
  | .tag => 236
  | .length => 180

def shortDisp : Field → BitVec 13
  | .block => 298
  | .tag => 226
  | .length => 170

theorem boundStep0 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 0)).run s = .ok (.BTYPE (backwardsDisp k,rr 10,rr 11,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x12a5ea63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x0ea5e663).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x0aa5ea63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

theorem boundStep4 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 4)).run s = .ok (.RTYPE (rr 10,rr 11,rr 12,.SUB)) s := by
  have raw : (decodeAt (guardOffset k + 4)).run s = (encdec_backwards 0x40a58633).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep8 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (guardOffset k + 8)).run s = .ok (.C_LI (2,rr 13)) s := by
  have raw : (decodeAt (guardOffset k + 8)).run s = (encdec_compressed_backwards 0x4689).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep10 (k : Field) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 10)).run s = .ok (.BTYPE (shortDisp k,rr 13,rr 12,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x12d66563).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x0ed66163).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x0ad66563).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

end Quic.OnEE.RISCV64
