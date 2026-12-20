import Proofs.QuicOnClientHelloRISCV64Reject

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.OnClientHello.Registered
private abbrev cr : BitVec 3 → cregidx := .Cregidx

def guardOffset : ExtensionField → Nat
  | .tag => 466
  | .length => 524

def backwardsDisp : ExtensionField → BitVec 13
  | .tag => 946
  | .length => 888

def shortDisp : ExtensionField → BitVec 13
  | .tag => 936
  | .length => 878

theorem boundStep0 (k : ExtensionField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 0)).run s = .ok (.BTYPE (backwardsDisp k,rr 10,rr 11,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x3aa5e963).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x36a5ec63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

theorem boundStep4 (k : ExtensionField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 4)).run s = .ok (.RTYPE (rr 10,rr 11,rr 12,.SUB)) s := by
  have raw : (decodeAt (guardOffset k + 4)).run s = (encdec_backwards 0x40a58633).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep8 (k : ExtensionField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (guardOffset k + 8)).run s = .ok (.C_LI (2,rr 13)) s := by
  have raw : (decodeAt (guardOffset k + 8)).run s = (encdec_compressed_backwards 0x4689).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep10 (k : ExtensionField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 10)).run s = .ok (.BTYPE (shortDisp k,rr 13,rr 12,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x3ad66463).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x36d66763).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

end Quic.OnClientHello.RISCV64
