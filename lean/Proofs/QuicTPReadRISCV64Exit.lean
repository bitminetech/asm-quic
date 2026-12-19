import Proofs.QuicTPReadRISCV64Init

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

theorem atExit0 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1054).run s = .ok (.C_LI (8, rr 10)) s := by
  change (encdec_compressed_backwards 0x4521).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit1 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1056).run s = .ok (.C_LDSP (0, rr 1)) s := by
  change (encdec_compressed_backwards 0x6082).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit2 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1058).run s = .ok (.C_LDSP (1, rr 8)) s := by
  change (encdec_compressed_backwards 0x6422).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit3 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1060).run s = .ok (.C_LDSP (2, rr 9)) s := by
  change (encdec_compressed_backwards 0x64c2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit4 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1062).run s = .ok (.C_LDSP (3, rr 18)) s := by
  change (encdec_compressed_backwards 0x6962).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit5 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1064).run s = .ok (.C_LDSP (4, rr 19)) s := by
  change (encdec_compressed_backwards 0x7982).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit6 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1066).run s = .ok (.C_LDSP (5, rr 20)) s := by
  change (encdec_compressed_backwards 0x7a22).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit7 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1068).run s = .ok (.C_LDSP (6, rr 21)) s := by
  change (encdec_compressed_backwards 0x7ac2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit8 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1070).run s = .ok (.C_LDSP (7, rr 22)) s := by
  change (encdec_compressed_backwards 0x7b62).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit9 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1072).run s = .ok (.C_LDSP (8, rr 23)) s := by
  change (encdec_compressed_backwards 0x6b86).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit10 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1074).run s = .ok (.C_LDSP (9, rr 24)) s := by
  change (encdec_compressed_backwards 0x6c26).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit11 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1076).run s = .ok (.C_LDSP (10, rr 25)) s := by
  change (encdec_compressed_backwards 0x6cc6).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit12 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1078).run s = .ok (.C_LDSP (11, rr 26)) s := by
  change (encdec_compressed_backwards 0x6d66).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit13 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1080).run s = .ok (.C_LDSP (12, rr 27)) s := by
  change (encdec_compressed_backwards 0x7d86).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit14 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1082).run s = .ok (.C_ADDI16SP 17) s := by
  change (encdec_compressed_backwards 0x6151).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit15 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1084).run s = .ok (.C_JR (rr 1)) s := by
  change (encdec_compressed_backwards 0x8082).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

end Quic.TPRead.RISCV64
