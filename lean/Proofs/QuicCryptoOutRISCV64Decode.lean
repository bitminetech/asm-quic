import Expected.QuicCryptoOutRISCV64Program
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.CryptoOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

private abbrev r : BitVec 5 → regidx := .Regidx

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private abbrev cr : BitVec 3 → cregidx := .Cregidx

theorem decode_7119 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7119).run s = .ok (.C_ADDI16SP (-8)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e006 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe006).run s = .ok (.C_SDSP (0, r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe422).run s = .ok (.C_SDSP (1, r 8)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e826 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe826).run s = .ok (.C_SDSP (2, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_ec4a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xec4a).run s = .ok (.C_SDSP (3, r 18)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f04e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf04e).run s = .ok (.C_SDSP (4, r 19)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f452 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf452).run s = .ok (.C_SDSP (5, r 20)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f856 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf856).run s = .ok (.C_SDSP (6, r 21)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_fc5a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xfc5a).run s = .ok (.C_SDSP (7, r 22)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e0de (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe0de).run s = .ok (.C_SDSP (8, r 23)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e4e2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe4e2).run s = .ok (.C_SDSP (9, r 24)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_84aa (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x84aa).run s = .ok (.C_MV (r 9, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8a2e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8a2e).run s = .ok (.C_MV (r 20, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_00063983 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00063983).run s = .ok (.LOAD (0, r 12, r 19, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_99a6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x99a6).run s = .ok (.C_ADD (r 19, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_00863903 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00863903).run s = .ok (.LOAD (8, r 12, r 18, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_9926 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x9926).run s = .ok (.C_ADD (r 18, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_01063a83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01063a83).run s = .ok (.LOAD (16, r 12, r 21, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6285 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6285).run s = .ok (.C_LUI (1, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_12c1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x12c1).run s = .ok (.C_ADDI (-16, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0952ea63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0952ea63).run s = .ok (.BTYPE (148, r 21, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6289 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6289).run s = .ok (.C_LUI (2, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_d1028293 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xd1028293).run s = .ok (.ITYPE (3344, r 5, r 5, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_415282b3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x415282b3).run s = .ok (.RTYPE (r 21, r 5, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_00093303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00093303).run s = .ok (.LOAD (0, r 18, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0862e163 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0862e163).run s = .ok (.BTYPE (130, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0009b283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0009b283).run s = .ok (.LOAD (0, r 19, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_02029463 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02029463).run s = .ok (.BTYPE (40, r 0, r 5, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f896 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf896).run s = .ok (.C_SDSP (14, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8526 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8526).run s = .ok (.C_MV (r 10, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_188c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x188c).run s = .ok (.C_ADDI4SPN (cr 3, 28)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_18b0 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x18b0).run s = .ok (.C_ADDI4SPN (cr 4, 30)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f18fb0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xf18fb0ef).run s = .ok (.JAL (-18664, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_72e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x72e6).run s = .ok (.C_LDSP (15, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_06028063 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x06028063).run s = .ok (.BTYPE (96, r 0, r 5, .BEQ)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0059b023 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0059b023).run s = .ok (.STORE (0, r 5, r 19, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0009b423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0009b423).run s = .ok (.STORE (8, r 0, r 19, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0009b823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0009b823).run s = .ok (.STORE (16, r 0, r 19, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_a809 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xa809).run s = .ok (.C_J (9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0089b303 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0089b303).run s = .ok (.LOAD (8, r 19, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0462e363 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0462e363).run s = .ok (.BTYPE (70, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f8d6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf8d6).run s = .ok (.C_SDSP (14, r 21)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_fc82 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xfc82).run s = .ok (.C_SDSP (15, r 0)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_854a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x854a).run s = .ok (.C_MV (r 10, r 18)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_85d2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x85d2).run s = .ok (.C_MV (r 11, r 20)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_1890 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x1890).run s = .ok (.C_ADDI4SPN (cr 4, 28)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_857ff0ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x857ff0ef).run s = .ok (.JAL (-1962, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_92a6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x92a6).run s = .ok (.C_ADD (r 5, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_929a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x929a).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_9356 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x9356).run s = .ok (.C_ADD (r 6, r 21)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_4381 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4381).run s = .ok (.C_LI (0, r 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_01538c63 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01538c63).run s = .ok (.BTYPE (24, r 21, r 7, .BEQ)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_007a0e33 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x007a0e33).run s = .ok (.RTYPE (r 7, r 20, r 28, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_000e4e83 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x000e4e83).run s = .ok (.LOAD (0, r 28, r 29, true, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_00728e33 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00728e33).run s = .ok (.RTYPE (r 7, r 5, r 28, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_01de0023 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01de0023).run s = .ok (.STORE (0, r 29, r 28, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0385 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x0385).run s = .ok (.C_ADDI (1, r 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_b7ed (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xb7ed).run s = .ok (.C_J (-11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0069b423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0069b423).run s = .ok (.STORE (8, r 6, r 19, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_4501 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_a021 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xa021).run s = .ok (.C_J (4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_4509 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4509).run s = .ok (.C_LI (2, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_a011 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xa011).run s = .ok (.C_J (2)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_4505 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4505).run s = .ok (.C_LI (1, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6082 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6082).run s = .ok (.C_LDSP (0, r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6422 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6422).run s = .ok (.C_LDSP (1, r 8)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_64c2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x64c2).run s = .ok (.C_LDSP (2, r 9)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6962 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6962).run s = .ok (.C_LDSP (3, r 18)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7982 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7982).run s = .ok (.C_LDSP (4, r 19)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7a22 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7a22).run s = .ok (.C_LDSP (5, r 20)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7ac2 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7ac2).run s = .ok (.C_LDSP (6, r 21)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7b62 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7b62).run s = .ok (.C_LDSP (7, r 22)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6b86 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6b86).run s = .ok (.C_LDSP (8, r 23)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6c26 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6c26).run s = .ok (.C_LDSP (9, r 24)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6109 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6109).run s = .ok (.C_ADDI16SP (8)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8082 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

end Quic.CryptoOut.RISCV64
