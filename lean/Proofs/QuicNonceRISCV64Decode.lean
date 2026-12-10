import Models.QuicNonceRISCV64
import Proofs.RISCV64LinuxRAM
import LeanRV64D.Fetch

noncomputable section
namespace Quic.Nonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decode_loadIVLow (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6914).run s = .ok (.C_LD (2, c 2, c 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_storeIVLow (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe214).run s = .ok (.C_SD (0, c 4, c 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_storeIVHigh (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xc618).run s = .ok (.C_SW (2, c 4, c 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_initIndex (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4681).run s = .ok (.C_LI (0, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_addIndex (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x97b6).run s = .ok (.C_ADD (r 15, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_increment (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x0685).run s = .ok (.C_ADDI (1, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_decrement (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x1761).run s = .ok (.C_ADDI (-8, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_clearStatus (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_return (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, compressed, ↓reduceIte]
  rfl

theorem decode_loadIVHigh (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01856703).run s = .ok (.LOAD (24, r 10, r 14, true, 4)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_loadNumber (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0005b283).run s = .ok (.LOAD (0, r 11, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_storePadding (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00062623).run s = .ok (.STORE (12, r 0, r 12, 4)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_initShift (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x03800713).run s = .ok (.ITYPE (56, r 0, r 14, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_startAddress (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00460793).run s = .ok (.ITYPE (4, r 12, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_readByte (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0007c803).run s = .ok (.LOAD (0, r 15, r 16, true, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_selectByte (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00e2d8b3).run s = .ok (.RTYPE (r 14, r 5, r 17, .SRL)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_xorByte (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01184833).run s = .ok (.RTYPE (r 17, r 16, r 16, .XOR)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_writeByte (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01078023).run s = .ok (.STORE (0, r 16, r 15, 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

theorem decode_loopBranch (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xfe0753e3).run s = .ok (.BTYPE (-26, r 0, r 14, .BGE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, landing, ↓reduceIte]
  rfl

end Quic.Nonce.RISCV64
