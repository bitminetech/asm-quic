import Proofs.QuicStreamFrameRISCV64Move

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst40 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 40).run s = .ok (.LOAD (32,rr 20,rr 9,false,8)) s := by
  change (encdec_backwards 0x020a3483).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst44 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 44).run s = .ok (.C_ADD (rr 9,rr 25)) s := by
  change (encdec_compressed_backwards 0x94e6).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst46 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 46).run s = .ok (.ITYPE (40,rr 20,rr 24,.ADDI)) s := by
  change (encdec_backwards 0x028a0c13).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst50 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 50).run s = .ok (.C_LI (1,rr 5)) s := by
  change (encdec_compressed_backwards 0x4285).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst52 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 52).run s = .ok (.C_SDSP (28,rr 5)) s := by
  change (encdec_compressed_backwards 0xf196).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst54 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 54).run s = .ok (.C_MV (rr 10,rr 9)) s := by
  change (encdec_compressed_backwards 0x8526).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst56 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 56).run s = .ok (.ITYPE (40,rr 21,rr 11,.ADDI)) s := by
  change (encdec_backwards 0x028a8593).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst60 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 60).run s = .ok (.C_MV (rr 12,rr 24)) s := by
  change (encdec_compressed_backwards 0x8662).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst62 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 62).run s = .ok (.C_ADDI4SPN (.Cregidx 5,56)) s := by
  change (encdec_compressed_backwards 0x1194).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst64 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 64).run s = .ok (.C_ADDI4SPN (.Cregidx 6,58)) s := by
  change (encdec_compressed_backwards 0x11b8).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.StreamFrame.RISCV64
