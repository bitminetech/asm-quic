import Proofs.QuicStreamTellRISCV64ConnExecute
import Proofs.QuicStreamTellHandles
import Proofs.QuicStreamTellRISCV64Launch

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst134 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 134).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst136 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 136).run s = .ok (.C_MV (rr 11,rr 18)) s := by
  change (encdec_compressed_backwards 0x85ca).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst138 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 138).run s = .ok (.ITYPE (16,rr 19,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x01098613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst146 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 146).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst148 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 148).run s = .ok (.C_MV (rr 11,rr 9)) s := by
  change (encdec_compressed_backwards 0x85a6).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst150 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 150).run s = .ok (.ITYPE (24,rr 19,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x01898613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst282 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 282).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst284 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 284).run s = .ok (.C_MV (rr 11,rr 18)) s := by
  change (encdec_compressed_backwards 0x85ca).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst286 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 286).run s = .ok (.ITYPE (16,rr 23,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x010b8613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst496 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 496).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst498 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 498).run s = .ok (.C_MV (rr 11,rr 18)) s := by
  change (encdec_compressed_backwards 0x85ca).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst500 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 500).run s = .ok (.ITYPE (16,rr 19,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x01098613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst588 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 588).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst590 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 590).run s = .ok (.C_MV (rr 11,rr 18)) s := by
  change (encdec_compressed_backwards 0x85ca).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst592 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 592).run s = .ok (.ITYPE (16,rr 19,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x01098613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst686 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 686).run s = .ok (.C_MV (rr 10,rr 25)) s := by
  change (encdec_compressed_backwards 0x8566).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst688 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 688).run s = .ok (.C_MV (rr 11,rr 18)) s := by
  change (encdec_compressed_backwards 0x85ca).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst690 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 690).run s = .ok (.ITYPE (16,rr 19,rr 12,.ADDI)) s := by
  change (encdec_backwards 0x01098613).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.StreamTell.RISCV64
