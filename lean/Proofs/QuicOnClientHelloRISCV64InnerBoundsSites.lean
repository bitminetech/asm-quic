import Proofs.QuicOnClientHelloInnerField
import Proofs.QuicOnClientHelloRISCV64Parameters

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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

def guardOffset : InnerField → Nat
  | .version => 692
  | .groups => 762
  | .group => 830
  | .shares => 908
  | .shareGroup => 976
  | .shareLength => 1036

def backwardsDisp : InnerField → BitVec 13
  | .version => 720
  | .groups => 650
  | .group => 582
  | .shares => 504
  | .shareGroup => 436
  | .shareLength => 376

def shortDisp : InnerField → BitVec 13
  | .version => 710
  | .groups => 640
  | .group => 572
  | .shares => 494
  | .shareGroup => 426
  | .shareLength => 366

theorem boundStep0 (k : InnerField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 0)).run s = .ok (.BTYPE (backwardsDisp k,rr 10,rr 11,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x2ca5e863).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x28a5e563).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x24a5e363).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x1ea5ec63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x1aa5ea63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x16a5ec63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

theorem boundStep4 (k : InnerField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 4)).run s = .ok (.RTYPE (rr 10,rr 11,rr 12,.SUB)) s := by
  have raw : (decodeAt (guardOffset k + 4)).run s = (encdec_backwards 0x40a58633).run s := by cases k <;> rfl
  rw [raw]
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep8 (k : InnerField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt (guardOffset k + 8)).run s = .ok (.C_LI (2,rr 13)) s := by
  have raw : (decodeAt (guardOffset k + 8)).run s = (encdec_compressed_backwards 0x4689).run s := by cases k <;> rfl
  rw [raw]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem boundStep10 (k : InnerField) (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (guardOffset k + 10)).run s = .ok (.BTYPE (shortDisp k,rr 13,rr 12,.BLTU)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  cases k
  · change (encdec_backwards 0x2cd66363).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x28d66063).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x22d66e63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x1ed66763).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x1ad66563).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0x16d66763).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
    all_goals rfl

end Quic.OnClientHello.RISCV64.Inner
