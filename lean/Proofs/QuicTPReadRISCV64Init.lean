import Proofs.QuicTPReadRISCV64Begin

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem atInit1 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 2).run s = .ok (.C_SDSP (0, rr 1)) s := by
  change (encdec_compressed_backwards 0xe006).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit2 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 4).run s = .ok (.C_SDSP (1, rr 8)) s := by
  change (encdec_compressed_backwards 0xe422).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit3 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 6).run s = .ok (.C_SDSP (2, rr 9)) s := by
  change (encdec_compressed_backwards 0xe826).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit4 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 8).run s = .ok (.C_SDSP (3, rr 18)) s := by
  change (encdec_compressed_backwards 0xec4a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit5 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 10).run s = .ok (.C_SDSP (4, rr 19)) s := by
  change (encdec_compressed_backwards 0xf04e).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit6 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 12).run s = .ok (.C_SDSP (5, rr 20)) s := by
  change (encdec_compressed_backwards 0xf452).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit7 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 14).run s = .ok (.C_SDSP (6, rr 21)) s := by
  change (encdec_compressed_backwards 0xf856).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit8 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 16).run s = .ok (.C_SDSP (7, rr 22)) s := by
  change (encdec_compressed_backwards 0xfc5a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit9 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 18).run s = .ok (.C_SDSP (8, rr 23)) s := by
  change (encdec_compressed_backwards 0xe0de).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit10 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 20).run s = .ok (.C_SDSP (9, rr 24)) s := by
  change (encdec_compressed_backwards 0xe4e2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit11 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 22).run s = .ok (.C_SDSP (10, rr 25)) s := by
  change (encdec_compressed_backwards 0xe8e6).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit12 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 24).run s = .ok (.C_SDSP (11, rr 26)) s := by
  change (encdec_compressed_backwards 0xecea).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit13 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 26).run s = .ok (.C_SDSP (12, rr 27)) s := by
  change (encdec_compressed_backwards 0xf0ee).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit14 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 28).run s = .ok (.C_MV (rr 19, rr 10)) s := by
  change (encdec_compressed_backwards 0x89aa).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit15 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 30).run s = .ok (.C_MV (rr 20, rr 11)) s := by
  change (encdec_compressed_backwards 0x8a2e).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit16 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 32).run s = .ok (.C_LI (0, rr 21)) s := by
  change (encdec_compressed_backwards 0x4a81).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit17 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 34).run s = .ok (.C_SDSP (22, rr 0)) s := by
  change (encdec_compressed_backwards 0xf902).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit18 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 36).run s = .ok (.C_LUI (16, rr 5)) s := by
  change (encdec_compressed_backwards 0x62c1).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit19 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 38).run s = .ok (.C_ADDI (-9, rr 5)) s := by
  change (encdec_compressed_backwards 0x12dd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit20 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 40).run s = .ok (.C_SDSP (23, rr 5)) s := by
  change (encdec_compressed_backwards 0xfd16).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit21 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 42).run s = .ok (.C_SDSP (24, rr 0)) s := by
  change (encdec_compressed_backwards 0xe182).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit22 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 44).run s = .ok (.C_SDSP (25, rr 0)) s := by
  change (encdec_compressed_backwards 0xe582).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit23 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 46).run s = .ok (.C_SDSP (26, rr 0)) s := by
  change (encdec_compressed_backwards 0xe982).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit24 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 48).run s = .ok (.C_SDSP (27, rr 0)) s := by
  change (encdec_compressed_backwards 0xed82).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit25 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 50).run s = .ok (.C_LI (3, rr 5)) s := by
  change (encdec_compressed_backwards 0x428d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit26 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 52).run s = .ok (.C_SDSP (28, rr 5)) s := by
  change (encdec_compressed_backwards 0xf196).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit27 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 54).run s = .ok (.C_LUI (6, rr 5)) s := by
  change (encdec_compressed_backwards 0x6299).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit28 (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 56).run s = .ok (.ITYPE (424, rr 5, rr 5, .ADDI)) s := by
  change (encdec_backwards 0x1a828293).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause, cfi, ↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

theorem atInit29 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 60).run s = .ok (.C_SDSP (29, rr 5)) s := by
  change (encdec_compressed_backwards 0xf596).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit30 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 62).run s = .ok (.C_LI (2, rr 5)) s := by
  change (encdec_compressed_backwards 0x4289).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atInit31 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 64).run s = .ok (.C_SDSP (30, rr 5)) s := by
  change (encdec_compressed_backwards 0xf996).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
