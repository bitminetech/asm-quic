import Expected.QuicConnFreeRISCV64Engine
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.ConnFree.RISCV64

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

theorem decode_7175 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7175).run s = .ok (.C_ADDI16SP (-9)) s := by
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

theorem decode_e8e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe8e6).run s = .ok (.C_SDSP (10, r 25)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_ecea (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xecea).run s = .ok (.C_SDSP (11, r 26)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f0ee (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf0ee).run s = .ok (.C_SDSP (12, r 27)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8caa (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8caa).run s = .ok (.C_MV (r 25, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6184 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6184).run s = .ok (.C_LD (0, cr 3, cr 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_94e6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x94e6).run s = .ok (.C_ADD (r 9, r 25)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7f04b503 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7f04b503).run s = .ok (.LOAD (2032, r 9, r 10, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_e12a (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe12a).run s = .ok (.C_SDSP (16, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_010c (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x010c).run s = .ok (.C_ADDI4SPN (cr 3, 32)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8566 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8566).run s = .ok (.C_MV (r 10, r 25)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_924f80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x924f80ef).run s = .ok (.JAL (-32476, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7ff48f93 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff48f93).run s = .ok (.ITYPE (2047, r 9, r 31, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_091fba03 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x091fba03).run s = .ok (.LOAD (145, r 31, r 20, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_020a0863 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x020a0863).run s = .ok (.BTYPE (48, r 0, r 20, .BEQ)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_099fb283 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x099fb283).run s = .ok (.LOAD (153, r 31, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_029e (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x029e).run s = .ok (.C_SLLI (7, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_014c8333 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x014c8333).run s = .ok (.RTYPE (r 20, r 25, r 6, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_9316 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x9316).run s = .ok (.C_ADD (r 6, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_00033503 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00033503).run s = .ok (.LOAD (0, r 6, r 10, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_c511 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xc511).run s = .ok (.C_BEQZ (6, cr 2)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8f8f80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8f8f80ef).run s = .ok (.JAL (-32520, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8552 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8552).run s = .ok (.C_MV (r 10, r 20)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8ecf80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8ecf80ef).run s = .ok (.JAL (-32532, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_1484b503 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x1484b503).run s = .ok (.LOAD (328, r 9, r 10, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8def80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8def80ef).run s = .ok (.JAL (-32546, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_15848913 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x15848913).run s = .ok (.ITYPE (344, r 9, r 18, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_498d (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x498d).run s = .ok (.C_LI (3, r 19)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_17093503 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x17093503).run s = .ok (.LOAD (368, r 18, r 10, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8caf80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8caf80ef).run s = .ok (.JAL (-32566, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_18893503 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x18893503).run s = .ok (.LOAD (392, r 18, r 10, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_8bcf80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8bcf80ef).run s = .ok (.JAL (-32580, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_16093823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x16093823).run s = .ok (.STORE (368, r 0, r 18, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_18093423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x18093423).run s = .ok (.STORE (392, r 0, r 18, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_1f090913 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x1f090913).run s = .ok (.ITYPE (496, r 18, r 18, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_19fd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x19fd).run s = .ok (.C_ADDI (-1, r 19)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_fc099be3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xfc099be3).run s = .ok (.BTYPE (-42, r 0, r 19, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_089fb903 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x089fb903).run s = .ok (.LOAD (137, r 31, r 18, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_52fd (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x52fd).run s = .ok (.C_LI (-1, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_02590263 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02590263).run s = .ok (.BTYPE (36, r 5, r 18, .BEQ)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_f8ca (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xf8ca).run s = .ok (.C_SDSP (14, r 18)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_3a0c8513 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x3a0c8513).run s = .ok (.ITYPE (928, r 25, r 10, .ADDI)) s := by
  unfold encdec_backwards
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

theorem decode_ddef80ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xddef80ef).run s = .ok (.JAL (-31266, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7566 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7566).run s = .ok (.C_LDSP (15, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_9566 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x9566).run s = .ok (.C_ADD (r 10, r 25)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_01853903 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01853903).run s = .ok (.LOAD (24, r 10, r 18, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_18ac (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x18ac).run s = .ok (.C_ADDI4SPN (cr 3, 30)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0df010ef (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0df010ef).run s = .ok (.JAL (6366, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_bff1 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xbff1).run s = .ok (.C_J (-18)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7e04b823 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7e04b823).run s = .ok (.STORE (2032, r 0, r 9, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_080fb8a3 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x080fb8a3).run s = .ok (.STORE (145, r 0, r 31, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_1404b423 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x1404b423).run s = .ok (.STORE (328, r 0, r 9, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_0004a223 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0004a223).run s = .ok (.STORE (4, r 0, r 9, 4)) s := by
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

theorem decode_6cc6 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6cc6).run s = .ok (.C_LDSP (10, r 25)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6d66 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6d66).run s = .ok (.C_LDSP (11, r 26)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_7d86 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x7d86).run s = .ok (.C_LDSP (12, r 27)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  all_goals rfl

theorem decode_6149 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6149).run s = .ok (.C_ADDI16SP (9)) s := by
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

end Quic.ConnFree.RISCV64
