import Proofs.QuicOnClientHelloRISCV64Init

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

theorem atExit1 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1450).run s = .ok (.C_LDSP (0, rr 1)) s := by
  change (encdec_compressed_backwards 0x6082).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit2 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1452).run s = .ok (.C_LDSP (1, rr 8)) s := by
  change (encdec_compressed_backwards 0x6422).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit3 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1454).run s = .ok (.C_LDSP (2, rr 9)) s := by
  change (encdec_compressed_backwards 0x64c2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit4 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1456).run s = .ok (.C_LDSP (3, rr 18)) s := by
  change (encdec_compressed_backwards 0x6962).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit5 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1458).run s = .ok (.C_LDSP (4, rr 19)) s := by
  change (encdec_compressed_backwards 0x7982).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit6 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1460).run s = .ok (.C_LDSP (5, rr 20)) s := by
  change (encdec_compressed_backwards 0x7a22).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit7 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1462).run s = .ok (.C_LDSP (6, rr 21)) s := by
  change (encdec_compressed_backwards 0x7ac2).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit8 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1464).run s = .ok (.C_LDSP (7, rr 22)) s := by
  change (encdec_compressed_backwards 0x7b62).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit9 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1466).run s = .ok (.C_LDSP (8, rr 23)) s := by
  change (encdec_compressed_backwards 0x6b86).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit10 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1468).run s = .ok (.C_LDSP (9, rr 24)) s := by
  change (encdec_compressed_backwards 0x6c26).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit11 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1470).run s = .ok (.C_LDSP (10, rr 25)) s := by
  change (encdec_compressed_backwards 0x6cc6).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit12 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1472).run s = .ok (.C_LDSP (11, rr 26)) s := by
  change (encdec_compressed_backwards 0x6d66).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit13 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1474).run s = .ok (.C_LDSP (12, rr 27)) s := by
  change (encdec_compressed_backwards 0x7d86).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit14 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1476).run s = .ok (.C_ADDI16SP 11) s := by
  change (encdec_compressed_backwards 0x614d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

theorem atExit15 (s : RAMMachine) (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1478).run s = .ok (.C_JR (rr 1)) s := by
  change (encdec_compressed_backwards 0x8082).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, zca, ↓reduceIte]
  all_goals rfl

end Quic.OnClientHello.RISCV64
