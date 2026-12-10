import Models.QuicPNDecodeRISCV64Fixed
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.PNDecode.RISCV64Fixed
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private theorem runDecodeRegister (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem decodeSite0 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6108).run m = .ok (.C_LD (0, c 2, c 2)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite2 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x618c).run m = .ok (.C_LD (0, c 3, c 3)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite4 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6210).run m = .ok (.C_LD (0, c 4, c 4)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite6 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0xff858713).run m = .ok (.ITYPE ((-8), r 11, r 14, .ADDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite10 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x9b1d).run m = .ok (.C_ANDI ((-25), c 6)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite12 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e03333).run m = .ok (.RTYPE (r 14, r 0, r 6, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite16 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x0605).run m = .ok (.C_ADDI (1, r 12)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite18 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4285).run m = .ok (.C_LI (1, r 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite20 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x12fa).run m = .ok (.C_SLLI (62, r 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite22 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00c2b733).run m = .ok (.RTYPE (r 12, r 5, r 14, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite26 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e36333).run m = .ok (.RTYPE (r 14, r 6, r 6, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite30 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4705).run m = .ok (.C_LI (1, r 14)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite32 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00b71733).run m = .ok (.RTYPE (r 11, r 14, r 14, .SLL)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite36 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e533b3).run m = .ok (.RTYPE (r 14, r 10, r 7, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite40 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00175793).run m = .ok (.SHIFTIOP (1, r 14, r 15, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite44 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00b65833).run m = .ok (.RTYPE (r 11, r 12, r 16, .SRL)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite48 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00b81833).run m = .ok (.RTYPE (r 11, r 16, r 16, .SLL)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite52 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x982a).run m = .ok (.C_ADD (r 16, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite54 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00f808b3).run m = .ok (.RTYPE (r 15, r 16, r 17, .ADD)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite58 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01163e33).run m = .ok (.RTYPE (r 17, r 12, r 28, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite62 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x001e4e13).run m = .ok (.ITYPE (1, r 28, r 28, .XORI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite66 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x40e288b3).run m = .ok (.RTYPE (r 14, r 5, r 17, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite70 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01183eb3).run m = .ok (.RTYPE (r 17, r 16, r 29, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite74 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01de7e33).run m = .ok (.RTYPE (r 29, r 28, r 28, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite78 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00f608b3).run m = .ok (.RTYPE (r 15, r 12, r 17, .ADD)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite82 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0108beb3).run m = .ok (.RTYPE (r 16, r 17, r 29, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite86 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00e83f33).run m = .ok (.RTYPE (r 14, r 16, r 30, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite90 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01cf6f33).run m = .ok (.RTYPE (r 28, r 30, r 30, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite94 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x001f4f13).run m = .ok (.ITYPE (1, r 30, r 30, .XORI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite98 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01eefeb3).run m = .ok (.RTYPE (r 30, r 29, r 29, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite102 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x41c00e33).run m = .ok (.RTYPE (r 28, r 0, r 28, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite106 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x41d00eb3).run m = .ok (.RTYPE (r 29, r 0, r 29, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite110 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01c77e33).run m = .ok (.RTYPE (r 28, r 14, r 28, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite114 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01d77eb3).run m = .ok (.RTYPE (r 29, r 14, r 29, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite118 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x9872).run m = .ok (.C_ADD (r 16, r 28)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite120 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x41d80833).run m = .ok (.RTYPE (r 29, r 16, r 16, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite124 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x005838b3).run m = .ok (.RTYPE (r 5, r 16, r 17, .SLTU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite128 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0078f8b3).run m = .ok (.RTYPE (r 7, r 17, r 17, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite132 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0018c893).run m = .ok (.ITYPE (1, r 17, r 17, .XORI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite136 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x411008b3).run m = .ok (.RTYPE (r 17, r 0, r 17, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite140 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0038f893).run m = .ok (.ITYPE (3, r 17, r 17, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite144 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x40600333).run m = .ok (.RTYPE (r 6, r 0, r 6, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite148 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0xfff34513).run m = .ok (.ITYPE ((-1), r 6, r 10, .XORI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite152 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00a8f8b3).run m = .ok (.RTYPE (r 10, r 17, r 17, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite156 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00237513).run m = .ok (.ITYPE (2, r 6, r 10, .ANDI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite160 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01156533).run m = .ok (.RTYPE (r 17, r 10, r 10, .OR)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite164 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00153893).run m = .ok (.ITYPE (1, r 10, r 17, .SLTIU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite168 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x411008b3).run m = .ok (.RTYPE (r 17, r 0, r 17, .SUB)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite172 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01187833).run m = .ok (.RTYPE (r 17, r 16, r 16, .AND)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeSite176 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0106b023).run m = .ok (.STORE (0, r 16, r 13, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem decodeSite180 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, runDecodeRegister,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

def decodeEncoding : Encoding → SailM instruction
  | .short word => encdec_compressed_backwards word
  | .long word => encdec_backwards word

theorem decoded_image (m : RAMMachine)
    (short : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (long : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    decodedSites.map (fun (_, code, _) => (decodeEncoding code).run m) =
      decodedSites.map (fun (_, _, ast) => .ok ast m) := by
  simp only [decodedSites, List.map_cons, List.map_nil, decodeEncoding,
    decodeSite0 m short, decodeSite2 m short, decodeSite4 m short, decodeSite6 m long, decodeSite10 m short, decodeSite12 m long, decodeSite16 m short, decodeSite18 m short, decodeSite20 m short, decodeSite22 m long, decodeSite26 m long, decodeSite30 m short, decodeSite32 m long, decodeSite36 m long, decodeSite40 m long, decodeSite44 m long, decodeSite48 m long, decodeSite52 m short, decodeSite54 m long, decodeSite58 m long, decodeSite62 m long, decodeSite66 m long, decodeSite70 m long, decodeSite74 m long, decodeSite78 m long, decodeSite82 m long, decodeSite86 m long, decodeSite90 m long, decodeSite94 m long, decodeSite98 m long, decodeSite102 m long, decodeSite106 m long, decodeSite110 m long, decodeSite114 m long, decodeSite118 m short, decodeSite120 m long, decodeSite124 m long, decodeSite128 m long, decodeSite132 m long, decodeSite136 m long, decodeSite140 m long, decodeSite144 m long, decodeSite148 m long, decodeSite152 m long, decodeSite156 m long, decodeSite160 m long, decodeSite164 m long, decodeSite168 m long, decodeSite172 m long, decodeSite176 m long, decodeSite180 m short]

theorem decodedAt (m : RAMMachine) (offset : Nat) (code : Encoding) (ast : instruction)
    (known : (offset, code, ast) ∈ decodedSites)
    (short : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (long : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeEncoding code).run m = .ok ast m := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp known
  have atIndex := congrArg (fun xs => xs[i]?) (decoded_image m short long)
  have site : decodedSites[i]? = some (offset, code, ast) := by simp [hi, eq]
  simpa only [List.getElem?_map, site, Option.map_some, Option.some.injEq] using atIndex

theorem exactImage : decodedSites.flatMap (fun (_, code, _) => code.bytes) = bytes := by
  decide +kernel

theorem offsetsCoverImage :
    (decodedSites.map (fun (_, code, _) => code.bytes.length)).scanl Nat.add 0 =
      decodedSites.map (fun (offset, _, _) => offset) ++ [bytes.length] := by
  decide +kernel

private def compressedExpansion : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

private def dispatchExpansion : ExecutionResult → SailM ExecutionResult
  | .ExecuteAs (.LOAD (imm, src, dst, zero, width)) => execute_LOAD imm src dst zero width
  | .ExecuteAs (.ITYPE (imm, src, dst, op)) => execute_ITYPE imm src dst op
  | .ExecuteAs (.RTYPE (rs2, rs1, dst, op)) => execute_RTYPE rs2 rs1 dst op
  | .ExecuteAs (.SHIFTIOP (imm, src, dst, op)) => execute_SHIFTIOP imm src dst op
  | .ExecuteAs (.JALR (imm, src, dst)) => execute_JALR imm src dst
  | other => pure other

/-- Verify the leaf's dispatch for each reached compressed instruction
against that instruction's pinned Sail ExecuteAs handler. -/
theorem compressedHandlers :
    decodedSites.map (fun (_, _, op) => (compressedExpansion op).map dispatchExpansion) =
      decodedSites.map (fun (_, code, op) => match code with
        | .short _ => some (executeSite op)
        | .long _ => none) := by
  rfl

end Quic.PNDecode.RISCV64Fixed
