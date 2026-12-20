import Proofs.QuicAppFramesRISCV64Byte

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst108 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 108).run s = .ok (.C_LI (30,rr 5)) s := by
  change (encdec_compressed_backwards 0x42f9).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst110 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 110).run s = .ok (.STORE (0,rr 5,rr 19,1)) s := by
  change (encdec_backwards 0x00598023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst114 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 114).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst304 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 304).run s = .ok (.C_LI (25,rr 5)) s := by
  change (encdec_compressed_backwards 0x42e5).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst306 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 306).run s = .ok (.STORE (0,rr 5,rr 19,1)) s := by
  change (encdec_backwards 0x00598023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst310 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 310).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 422).run s = .ok (.C_LI (16,rr 5)) s := by
  change (encdec_compressed_backwards 0x42c1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst424 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 424).run s = .ok (.STORE (0,rr 5,rr 19,1)) s := by
  change (encdec_backwards 0x00598023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst428 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 428).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst550 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 550).run s = .ok (.C_LI (18,rr 5)) s := by
  change (encdec_compressed_backwards 0x42c9).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst552 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 552).run s = .ok (.STORE (0,rr 5,rr 19,1)) s := by
  change (encdec_backwards 0x00598023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst556 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 556).run s = .ok (.C_ADDI (1,rr 19)) s := by
  change (encdec_compressed_backwards 0x0985).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.AppFrames.RISCV64
