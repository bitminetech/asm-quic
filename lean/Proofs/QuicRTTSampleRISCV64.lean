import Proofs.RISCV64RegisterPresence
import Requirements.QuicRTTSampleRISCV64
import Proofs.QuicRTTSampleReference
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RTTSample.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

set_option linter.unusedSimpArgs false

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x618c).run s = .ok (.C_LD (0, cr 3, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6705).run s = .ok (.C_LUI (1, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x8d070713).run s = .ok (.ITYPE (2256, r 14, r 14, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x972a).run s = .ok (.C_ADD (r 14, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe30c).run s = .ok (.C_SD (0, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02073283).run s = .ok (.LOAD (32, r 14, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x537d).run s = .ok (.C_LI (63, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00629d63).run s = .ok (.BTYPE (26, r 6, r 5, .BNE)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00629d63#32) 14 12)).run s =
      .ok .BNE s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode22 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0006b283).run s = .ok (.LOAD (0, r 13, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode26 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02573023).run s = .ok (.STORE (32, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode30 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe70c).run s = .ok (.C_SD (1, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xeb0c).run s = .ok (.C_SD (2, cr 6, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode34 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0015d293).run s = .ok (.SHIFTIOP (1, r 11, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode38 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573c23).run s = .ok (.STORE (24, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode42 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xa061).run s = .ok (.C_J 68) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode44 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00873283).run s = .ok (.LOAD (8, r 14, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode48 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0055f363).run s = .ok (.BTYPE (6, r 5, r 11, .BGEU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x0055f363#32) 14 12)).run s =
      .ok .BGEU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode52 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x82ae).run s = .ok (.C_MV (r 5, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode54 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573423).run s = .ok (.STORE (8, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode58 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6210).run s = .ok (.C_LD (0, cr 4, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode60 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x04853303).run s = .ok (.LOAD (72, r 10, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode64 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00837313).run s = .ok (.ITYPE (8, r 6, r 6, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode68 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00030963).run s = .ok (.BTYPE (18, r 0, r 6, .BEQ)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00030963#32) 14 12)).run s =
      .ok .BEQ s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode72 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50693).run s = .ok (.ITYPE (2047, r 10, r 13, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode76 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0316b303).run s = .ok (.LOAD (49, r 13, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode80 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00666363).run s = .ok (.BTYPE (6, r 6, r 12, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00666363#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode84 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x861a).run s = .ok (.C_MV (r 12, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode86 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40558333).run s = .ok (.RTYPE (r 5, r 11, r 6, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode90 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00c36363).run s = .ok (.BTYPE (6, r 12, r 6, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00c36363#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode94 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8d91).run s = .ok (.C_SUB (cr 3, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode96 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6b1c).run s = .ok (.C_LD (2, cr 6, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode98 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40b78833).run s = .ok (.RTYPE (r 11, r 15, r 16, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode102 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00b7f463).run s = .ok (.BTYPE (8, r 11, r 15, .BGEU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x00b7f463#32) 14 12)).run s =
      .ok .BGEU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem decode106 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x41000833).run s = .ok (.RTYPE (r 16, r 0, r 16, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode110 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01873883).run s = .ok (.LOAD (24, r 14, r 17, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode114 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0028d293).run s = .ok (.SHIFTIOP (2, r 17, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode118 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x405882b3).run s = .ok (.RTYPE (r 5, r 17, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode122 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00285313).run s = .ok (.SHIFTIOP (2, r 16, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode126 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x929a).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode128 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0038f893).run s = .ok (.ITYPE (3, r 17, r 17, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode132 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00387813).run s = .ok (.ITYPE (3, r 16, r 16, .ANDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode136 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01183333).run s = .ok (.RTYPE (r 17, r 16, r 6, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode140 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x406282b3).run s = .ok (.RTYPE (r 6, r 5, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode144 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573c23).run s = .ok (.STORE (24, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode148 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0037d293).run s = .ok (.SHIFTIOP (3, r 15, r 5, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode152 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x405782b3).run s = .ok (.RTYPE (r 5, r 15, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode156 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0035d313).run s = .ok (.SHIFTIOP (3, r 11, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode160 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x929a).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode162 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8b9d).run s = .ok (.C_ANDI (7, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode164 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x899d).run s = .ok (.C_ANDI (7, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode166 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00f5b333).run s = .ok (.RTYPE (r 15, r 11, r 6, .SLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode170 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x406282b3).run s = .ok (.RTYPE (r 6, r 5, r 5, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode174 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00573823).run s = .ok (.STORE (16, r 5, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode178 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl



private theorem decode180 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

/-- Every instruction-start offset is paired with its pinned Sail decoder result. -/
def decodedSites : List (Nat × instruction) :=
  [(0, .C_LD (0, cr 3, cr 3)),
   (2, .C_LUI (1, r 14)),
   (4, .ITYPE (2256, r 14, r 14, .ADDI)),
   (8, .C_ADD (r 14, r 10)),
   (10, .C_SD (0, cr 6, cr 3)),
   (12, .LOAD (32, r 14, r 5, false, 8)),
   (16, .C_LI (63, r 6)),
   (18, .BTYPE (26, r 6, r 5, .BNE)),
   (22, .LOAD (0, r 13, r 5, false, 8)),
   (26, .STORE (32, r 5, r 14, 8)),
   (30, .C_SD (1, cr 6, cr 3)),
   (32, .C_SD (2, cr 6, cr 3)),
   (34, .SHIFTIOP (1, r 11, r 5, .SRLI)),
   (38, .STORE (24, r 5, r 14, 8)),
   (42, .C_J 68),
   (44, .LOAD (8, r 14, r 5, false, 8)),
   (48, .BTYPE (6, r 5, r 11, .BGEU)),
   (52, .C_MV (r 5, r 11)),
   (54, .STORE (8, r 5, r 14, 8)),
   (58, .C_LD (0, cr 4, cr 4)),
   (60, .LOAD (72, r 10, r 6, false, 8)),
   (64, .ITYPE (8, r 6, r 6, .ANDI)),
   (68, .BTYPE (18, r 0, r 6, .BEQ)),
   (72, .ITYPE (2047, r 10, r 13, .ADDI)),
   (76, .LOAD (49, r 13, r 6, false, 8)),
   (80, .BTYPE (6, r 6, r 12, .BLTU)),
   (84, .C_MV (r 12, r 6)),
   (86, .RTYPE (r 5, r 11, r 6, .SUB)),
   (90, .BTYPE (6, r 12, r 6, .BLTU)),
   (94, .C_SUB (cr 3, cr 4)),
   (96, .C_LD (2, cr 6, cr 7)),
   (98, .RTYPE (r 11, r 15, r 16, .SUB)),
   (102, .BTYPE (8, r 11, r 15, .BGEU)),
   (106, .RTYPE (r 16, r 0, r 16, .SUB)),
   (110, .LOAD (24, r 14, r 17, false, 8)),
   (114, .SHIFTIOP (2, r 17, r 5, .SRLI)),
   (118, .RTYPE (r 5, r 17, r 5, .SUB)),
   (122, .SHIFTIOP (2, r 16, r 6, .SRLI)),
   (126, .C_ADD (r 5, r 6)),
   (128, .ITYPE (3, r 17, r 17, .ANDI)),
   (132, .ITYPE (3, r 16, r 16, .ANDI)),
   (136, .RTYPE (r 17, r 16, r 6, .SLTU)),
   (140, .RTYPE (r 6, r 5, r 5, .SUB)),
   (144, .STORE (24, r 5, r 14, 8)),
   (148, .SHIFTIOP (3, r 15, r 5, .SRLI)),
   (152, .RTYPE (r 5, r 15, r 5, .SUB)),
   (156, .SHIFTIOP (3, r 11, r 6, .SRLI)),
   (160, .C_ADD (r 5, r 6)),
   (162, .C_ANDI (7, cr 7)),
   (164, .C_ANDI (7, cr 3)),
   (166, .RTYPE (r 15, r 11, r 6, .SLTU)),
   (170, .RTYPE (r 6, r 5, r 5, .SUB)),
   (174, .STORE (16, r 5, r 14, 8)),
   (178, .C_LI (0, r 10)),
   (180, .C_JR (r 1))]

theorem decodedSiteOffsets : decodedSites.map Prod.fst = offsets := rfl

theorem decodeImage (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLpad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (off : Nat) (i : instruction) (site : (off, i) ∈ decodedSites) :
    (if halfword off &&& 3 = 3 then
      encdec_backwards (halfword (off + 2) ++ halfword off)
    else encdec_compressed_backwards (halfword off)).run s = .ok i s := by
  simp only [decodedSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩
  · exact decode0 s compressed
  · exact decode2 s compressed
  · exact decode4 s noLpad
  · exact decode8 s compressed
  · exact decode10 s compressed
  · exact decode12 s noLpad
  · exact decode16 s compressed
  · exact decode18 s noLpad
  · exact decode22 s noLpad
  · exact decode26 s noLpad
  · exact decode30 s compressed
  · exact decode32 s compressed
  · exact decode34 s noLpad
  · exact decode38 s noLpad
  · exact decode42 s compressed
  · exact decode44 s noLpad
  · exact decode48 s noLpad
  · exact decode52 s compressed
  · exact decode54 s noLpad
  · exact decode58 s compressed
  · exact decode60 s noLpad
  · exact decode64 s noLpad
  · exact decode68 s noLpad
  · exact decode72 s noLpad
  · exact decode76 s noLpad
  · exact decode80 s noLpad
  · exact decode84 s compressed
  · exact decode86 s noLpad
  · exact decode90 s noLpad
  · exact decode94 s compressed
  · exact decode96 s compressed
  · exact decode98 s noLpad
  · exact decode102 s noLpad
  · exact decode106 s noLpad
  · exact decode110 s noLpad
  · exact decode114 s noLpad
  · exact decode118 s noLpad
  · exact decode122 s noLpad
  · exact decode126 s compressed
  · exact decode128 s noLpad
  · exact decode132 s noLpad
  · exact decode136 s noLpad
  · exact decode140 s noLpad
  · exact decode144 s noLpad
  · exact decode148 s noLpad
  · exact decode152 s noLpad
  · exact decode156 s noLpad
  · exact decode160 s compressed
  · exact decode162 s compressed
  · exact decode164 s compressed
  · exact decode166 s noLpad
  · exact decode170 s noLpad
  · exact decode174 s noLpad
  · exact decode178 s compressed
  · exact decode180 s compressed

#print axioms decodeImage

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_store64 (s t : RAMMachine) (reg base : BitVec 5) (imm : BitVec 12) (data : BitVec 64)
    (read : (rX_bits (r reg)).run s = .ok data s)
    (write : (vmem_write (r base) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r reg) (r base) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl


private theorem fetchAt (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  exact fetch_from_mapping _ _ _ pc (c.codeAligned i hi) (zca_of_frame frame c.misa)
    (initialFetchGranules_to_fetchGranules (c.fetch s frame i hi))

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem alignedOffset (pointer : Address) (a : Nat) (p : pointer.toNat % 8 = 0)
    (off : a % 8 = 0) : (pointer + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, off]

private theorem readMapped (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : ReadAddress c.p a)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (memory : WordUnchanged c.p.entry s (c.physicalRead a))
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, modeRun⟩ := c.mode s frame.1
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have grant := c.load s frame a which memory
  have ram : OrdinaryRead c.map s a 8 (.Load .Data) :=
    ⟨c.physicalRead a, grant.translated, grant.data⟩
  have unm := grant.unmasked
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user modeRun ram aligned
  rwa [address] at read

private theorem writeMapped (c : Context) {s : RAMMachine} (reg : BitVec 5)
    (imm : BitVec 12) (off value : Address)
    (which : off = latestOffset ∨ off = firstOffset ∨ off = minimumOffset ∨ off = smoothedOffset ∨ off = varianceOffset)
    (address : c.p.conn + latestOffset + sign_extend (m := 64) imm = c.p.conn + off)
    (aligned : (c.p.conn + off).toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x14 = some (c.p.conn + latestOffset))
    (source : (rX_bits (r reg)).run s = .ok value s) :
    (execute_STORE imm (r reg) (r 14) 8).run s =
      .ok (.Retire_Success ()) (patchWord s (c.physical off) value) := by
  have rp : (rX_bits (r 14)).run s = .ok (c.p.conn + latestOffset) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ pointer]
  have lease := c.store s frame off (show WriteOffset off from which)
  have unm := lease.unmasked
  have writes := virtualWordWrite lease aligned value
  rw [← address] at unm writes
  have access : (vmem_write (r 14) (sign_extend (m := 64) imm) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s (c.physical off) value) := by
    change (rX_bits (.Regidx 14#5)).run s = .ok (c.p.conn + latestOffset) s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ _ _ _ value source access

private theorem patchRegs (s : RAMMachine) (ptr value : Address) :
    (patchWord s ptr value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem putMem (s : RAMMachine) (reg : Register) (value : RegisterType reg) :
    (put s reg value).mem = s.mem := rfl

private theorem patchMemCongr {s t : RAMMachine} (ptr value : Address) (same : s.mem = t.mem) :
    (patchWord s ptr value).mem = (patchWord t ptr value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, same]

private theorem unchangedReadOnly (c : Context) {s : RAMMachine} {a : Address}
    (frame : ProtectedFrame c.footprint c.p.entry s) (readOnly : ReadOnlyAddress c.p a) :
    WordUnchanged c.p.entry s (c.physicalRead a) :=
  fun i hi => (frame.2 _ (c.protectReadOnly a readOnly i hi)).symm

private theorem unchangedOfMem {entry s t : RAMMachine} {physical : Address}
    (mem : s.mem = t.mem) (unchanged : WordUnchanged entry t physical) :
    WordUnchanged entry s physical := by
  intro i hi
  rw [mem]
  exact unchanged i hi

private theorem outsideWord (c : Context) {a b : Address}
    (readable : WriteOffset a) (written : WriteOffset b) (distinct : a ≠ b)
    {i : Nat} (hi : i < 8) :
    ∀ j, j < 8 →
      (c.physical a + BitVec.ofNat 64 i).toNat ≠ (c.physical b + BitVec.ofNat 64 j).toNat :=
  fun j hj eq => c.distinctWords a b readable written distinct i hi j hj (BitVec.eq_of_toNat_eq eq)

private theorem unchangedAfterStore (c : Context) {s : RAMMachine} {a b value : Address}
    (readable : WriteOffset a) (written : WriteOffset b) (distinct : a ≠ b)
    (unchanged : WordUnchanged c.p.entry s (c.physical a)) :
    WordUnchanged c.p.entry (patchWord s (c.physical b) value) (c.physical a) :=
  fun i hi => (patchWord_outside _ _ _ _ (outsideWord c readable written distinct hi)).trans
    (unchanged i hi)

private theorem relativeDelta (base : Address) (n : Nat) :
    ((relativeAddress base n) - base).toNat = n % 2^64 := by
  rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
  exact BitVec.toNat_ofNat _ _

private theorem relativeAdvance (base : Address) (n m : Nat) :
    relativeAddress base n + BitVec.ofNat 64 m = relativeAddress base (n+m) := by
  simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]

private theorem frameSet (c : Context) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem frameStore (c : Context) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s) (off value : Address)
    (which : off = latestOffset ∨ off = firstOffset ∨ off = minimumOffset ∨ off = smoothedOffset ∨ off = varianceOffset) :
    ProtectedFrame c.footprint c.p.entry (patchWord s (c.physical off) value) :=
  frame_trans h (frame_patchWord _ _ _ _ (c.physicalSeparate off (show WriteOffset off from which)))



private theorem retainsChoice {s t u : RAMMachine} {p : Prop} [Decidable p]
    (yes : RetainsRegs s t) (no : RetainsRegs s u) :
    RetainsRegs s (if p then t else u) := by split <;> assumption

private theorem initializesKeeping (c : Context) (init : (before c).first = unset) :
    ∃ t, RetainsRegs c.p.entry t ∧ Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 55 := by
  let q0 := c.p.entry
  have frame0 : ProtectedFrame c.footprint c.p.entry q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [q0, relativeAddress] using c.pc

  let staged0 := put q0 .nextPC ((relativeAddress c.p.base 0) + 2#64)
  let effect0 := put staged0 .x11 (latest c)
  let q2 := put effect0 .PC (relativeAddress c.p.base 2)
  have sf0 : ProtectedFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have ef0 : ProtectedFrame c.footprint c.p.entry effect0 :=
    frameSet c sf0 .x11 _ (by simp [ScratchRegister])
  have frame2 : ProtectedFrame c.footprint c.p.entry q2 :=
    frameSet c ef0 .PC _ (by simp [ScratchRegister])
  have pc2 : q2.regs.get? .PC = some (relativeAddress c.p.base 2) := read_put _ .PC _
  have fetch0 : (fetch ()).run q0 = .ok (.F_RVC 0x618c) q0 := by
    rw [fetchAt c 0 (by decide) frame0 pc0]
    rfl
  have exe0 : (executeSite (.C_LD (0, cr 3, cr 3))).run staged0 = .ok (.Retire_Success ()) effect0 := by
    have hsrc : staged0.regs.get? .x11 = some (c.p.latestPtr) := by simp [staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged0 = .ok (c.p.latestPtr) staged0 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged0 .x11 _ hsrc]
    have access := readMapped c (r 11) (c.p.latestPtr) 0 (c.p.latestPtr) (by simp)
      (Or.inl (Or.inl rfl)) (c.latestExtent.1) sf0 (unchangedReadOnly c sf0 (Or.inl rfl)) rsrc
    change (execute_LOAD 0 (r 11) (r 11) false 8).run staged0 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged0 = .ok () staged0 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 2) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run q0 = .ok true q2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3))
      (relativeAddress c.p.base 0) (relativeAddress c.p.base 2) pc0 fetch0
      (decode0 q0 (zca_of_frame frame0 c.misa)) exe0 next0
  have trace0 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q2 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 0, some (c.p.latestPtr, 8), none)) (by
      simp only [observeAt, pc0, bind, Option.bind]
      rw [relativeDelta]
      simp [staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step0 h

  let staged2 := put q2 .nextPC ((relativeAddress c.p.base 2) + 2#64)
  let effect2 := put staged2 .x14 (4096)
  let q4 := put effect2 .PC (relativeAddress c.p.base 4)
  have sf2 : ProtectedFrame c.footprint c.p.entry staged2 :=
    frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
  have ef2 : ProtectedFrame c.footprint c.p.entry effect2 :=
    frameSet c sf2 .x14 _ (by simp [ScratchRegister])
  have frame4 : ProtectedFrame c.footprint c.p.entry q4 :=
    frameSet c ef2 .PC _ (by simp [ScratchRegister])
  have pc4 : q4.regs.get? .PC = some (relativeAddress c.p.base 4) := read_put _ .PC _
  have fetch2 : (fetch ()).run q2 = .ok (.F_RVC 0x6705) q2 := by
    rw [fetchAt c 2 (by decide) frame2 pc2]
    rfl
  have exe2 : (executeSite (.C_LUI (1, r 14))).run staged2 = .ok (.Retire_Success ()) effect2 := by
    rfl
  have next2 : effect2.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeSite).run q2 = .ok true q4 :=
    retire_compressed executeSite 0x6705 (.C_LUI (1, r 14))
      (relativeAddress c.p.base 2) (relativeAddress c.p.base 4) pc2 fetch2
      (decode2 q2 (zca_of_frame frame2 c.misa)) exe2 next2
  have trace2 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q4 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 2, none, none)) (by
      simp only [observeAt, pc2, bind, Option.bind]
      rw [relativeDelta]
      simp [staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step2 h

  let staged4 := put q4 .nextPC ((relativeAddress c.p.base 4) + 4#64)
  let effect4 := put staged4 .x14 (latestOffset)
  let q8 := put effect4 .PC (relativeAddress c.p.base 8)
  have sf4 : ProtectedFrame c.footprint c.p.entry staged4 :=
    frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
  have ef4 : ProtectedFrame c.footprint c.p.entry effect4 :=
    frameSet c sf4 .x14 _ (by simp [ScratchRegister])
  have frame8 : ProtectedFrame c.footprint c.p.entry q8 :=
    frameSet c ef4 .PC _ (by simp [ScratchRegister])
  have pc8 : q8.regs.get? .PC = some (relativeAddress c.p.base 8) := read_put _ .PC _
  have fetch4 : (fetch ()).run q4 = .ok (.F_Base 0x8d070713) q4 := by
    rw [fetchAt c 4 (by decide) frame4 pc4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe4 : (executeSite (.ITYPE (2256, r 14, r 14, .ADDI))).run staged4 = .ok (.Retire_Success ()) effect4 := by
    have hsrc : staged4.regs.get? .x14 = some (4096) := by simp [staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 14)).run staged4 = .ok (4096) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ hsrc]
    change (execute_ITYPE 2256 (r 14) (r 14) .ADDI).run staged4 = _
    simp only [execute_ITYPE, run_bind, rsrc, run_pure]
    rfl
  have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 8) := by
    simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step4 : (retireFetched executeSite).run q4 = .ok true q8 :=
    retire_base executeSite 0x8d070713 (.ITYPE (2256, r 14, r 14, .ADDI))
      (relativeAddress c.p.base 4) (relativeAddress c.p.base 8) pc4 fetch4
      (decode4 q4 (landingDisabled c frame4)) exe4 next4
  have trace4 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q8 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 4, none, none)) (by
      simp only [observeAt, pc4, bind, Option.bind]
      rw [relativeDelta]
      simp [staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step4 h

  let staged8 := put q8 .nextPC ((relativeAddress c.p.base 8) + 2#64)
  let effect8 := put staged8 .x14 (c.p.conn + latestOffset)
  let q10 := put effect8 .PC (relativeAddress c.p.base 10)
  have sf8 : ProtectedFrame c.footprint c.p.entry staged8 :=
    frameSet c frame8 .nextPC _ (by simp [ScratchRegister])
  have ef8 : ProtectedFrame c.footprint c.p.entry effect8 :=
    frameSet c sf8 .x14 _ (by simp [ScratchRegister])
  have frame10 : ProtectedFrame c.footprint c.p.entry q10 :=
    frameSet c ef8 .PC _ (by simp [ScratchRegister])
  have pc10 : q10.regs.get? .PC = some (relativeAddress c.p.base 10) := read_put _ .PC _
  have fetch8 : (fetch ()).run q8 = .ok (.F_RVC 0x972a) q8 := by
    rw [fetchAt c 8 (by decide) frame8 pc8]
    rfl
  have exe8 : (executeSite (.C_ADD (r 14, r 10))).run staged8 = .ok (.Retire_Success ()) effect8 := by
    have hdst : staged8.regs.get? .x14 = some (latestOffset) := by simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rdst : (rX_bits (r 14)).run staged8 = .ok (latestOffset) staged8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged8 .x14 _ hdst]
    have hsrc : staged8.regs.get? .x10 = some (c.p.conn) := by simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 10)).run staged8 = .ok (c.p.conn) staged8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged8 .x10 _ hsrc]
    change (execute_RTYPE (r 10) (r 14) (r 14) .ADD).run staged8 = _
    simp only [execute_RTYPE, run_bind, rdst, rsrc, run_pure]
    change (wX_bits (r 14) (latestOffset + c.p.conn) >>= fun _ => pure RETIRE_SUCCESS).run staged8 = _
    rw [BitVec.add_comm latestOffset]
    rfl
  have next8 : effect8.regs.get? .nextPC = some (relativeAddress c.p.base 10) := by
    simp [effect8, staged8, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step8 : (retireFetched executeSite).run q8 = .ok true q10 :=
    retire_compressed executeSite 0x972a (.C_ADD (r 14, r 10))
      (relativeAddress c.p.base 8) (relativeAddress c.p.base 10) pc8 fetch8
      (decode8 q8 (zca_of_frame frame8 c.misa)) exe8 next8
  have trace8 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q10 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 8, none, none)) (by
      simp only [observeAt, pc8, bind, Option.bind]
      rw [relativeDelta]
      simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step8 h

  let staged10 := put q10 .nextPC ((relativeAddress c.p.base 10) + 2#64)
  let effect10 := patchWord staged10 (c.physical latestOffset) (latest c)
  let q12 := put effect10 .PC (relativeAddress c.p.base 12)
  have sf10 : ProtectedFrame c.footprint c.p.entry staged10 :=
    frameSet c frame10 .nextPC _ (by simp [ScratchRegister])
  have ef10 : ProtectedFrame c.footprint c.p.entry effect10 :=
    frameStore c sf10 _ _ (by simp [latestOffset])
  have frame12 : ProtectedFrame c.footprint c.p.entry q12 :=
    frameSet c ef10 .PC _ (by simp [ScratchRegister])
  have pc12 : q12.regs.get? .PC = some (relativeAddress c.p.base 12) := read_put _ .PC _
  have fetch10 : (fetch ()).run q10 = .ok (.F_RVC 0xe30c) q10 := by
    rw [fetchAt c 10 (by decide) frame10 pc10]
    rfl
  have exe10 : (executeSite (.C_SD (0, cr 6, cr 3))).run staged10 = .ok (.Retire_Success ()) effect10 := by
    have hsrc : staged10.regs.get? .x11 = some (latest c) := by simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged10 = .ok (latest c) staged10 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x11 _ hsrc]
    change (execute_STORE 0 (r 11) (r 14) 8).run staged10 = _
    exact writeMapped c 11 0 latestOffset (latest c) (by simp [latestOffset])
      (by simp [latestOffset,latestOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2256 c.stateExtent.1 (by decide))
      sf10 (by simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next10 : effect10.regs.get? .nextPC = some (relativeAddress c.p.base 12) := by
    simp [effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step10 : (retireFetched executeSite).run q10 = .ok true q12 :=
    retire_compressed executeSite 0xe30c (.C_SD (0, cr 6, cr 3))
      (relativeAddress c.p.base 10) (relativeAddress c.p.base 12) pc10 fetch10
      (decode10 q10 (zca_of_frame frame10 c.misa)) exe10 next10
  have trace10 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q12 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 10, none, some (c.p.conn + latestOffset, 8))) (by
      simp only [observeAt, pc10, bind, Option.bind]
      rw [relativeDelta]
      simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step10 h

  let staged12 := put q12 .nextPC ((relativeAddress c.p.base 12) + 4#64)
  let effect12 := put staged12 .x5 ((before c).first)
  let q16 := put effect12 .PC (relativeAddress c.p.base 16)
  have sf12 : ProtectedFrame c.footprint c.p.entry staged12 :=
    frameSet c frame12 .nextPC _ (by simp [ScratchRegister])
  have ef12 : ProtectedFrame c.footprint c.p.entry effect12 :=
    frameSet c sf12 .x5 _ (by simp [ScratchRegister])
  have frame16 : ProtectedFrame c.footprint c.p.entry q16 :=
    frameSet c ef12 .PC _ (by simp [ScratchRegister])
  have pc16 : q16.regs.get? .PC = some (relativeAddress c.p.base 16) := read_put _ .PC _
  have fetch12 : (fetch ()).run q12 = .ok (.F_Base 0x02073283) q12 := by
    rw [fetchAt c 12 (by decide) frame12 pc12]
    simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe12 : (executeSite (.LOAD (32, r 14, r 5, false, 8))).run staged12 = .ok (.Retire_Success ()) effect12 := by
    have hsrc : staged12.regs.get? .x14 = some (c.p.conn + latestOffset) := by simp [staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 14)).run staged12 = .ok (c.p.conn + latestOffset) staged12 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged12 .x14 _ hsrc]
    have access := readMapped c (r 14) (c.p.conn + latestOffset) 32 (c.p.conn + firstOffset) (by simp [latestOffset, firstOffset, BitVec.add_assoc])
      (Or.inr (Or.inl rfl)) (alignedOffset _ 2288 c.stateExtent.1 (by decide)) sf12 (by
        rw [c.firstBacking]
        apply unchangedOfMem (t := effect10) rfl
        exact unchangedAfterStore c (by right; left; rfl) (Or.inl rfl) (by decide)
          (fun _ _ => rfl)) rsrc
    change (execute_LOAD 32 (r 14) (r 5) false 8).run staged12 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged12 = .ok () staged12 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next12 : effect12.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
    simp [effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step12 : (retireFetched executeSite).run q12 = .ok true q16 :=
    retire_base executeSite 0x02073283 (.LOAD (32, r 14, r 5, false, 8))
      (relativeAddress c.p.base 12) (relativeAddress c.p.base 16) pc12 fetch12
      (decode12 q12 (landingDisabled c frame12)) exe12 next12
  have trace12 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q16 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 12, some (c.p.conn + firstOffset, 8), none)) (by
      simp only [observeAt, pc12, bind, Option.bind]
      rw [relativeDelta]
      simp [staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step12 h

  let staged16 := put q16 .nextPC ((relativeAddress c.p.base 16) + 2#64)
  let effect16 := put staged16 .x6 (unset)
  let q18 := put effect16 .PC (relativeAddress c.p.base 18)
  have sf16 : ProtectedFrame c.footprint c.p.entry staged16 :=
    frameSet c frame16 .nextPC _ (by simp [ScratchRegister])
  have ef16 : ProtectedFrame c.footprint c.p.entry effect16 :=
    frameSet c sf16 .x6 _ (by simp [ScratchRegister])
  have frame18 : ProtectedFrame c.footprint c.p.entry q18 :=
    frameSet c ef16 .PC _ (by simp [ScratchRegister])
  have pc18 : q18.regs.get? .PC = some (relativeAddress c.p.base 18) := read_put _ .PC _
  have fetch16 : (fetch ()).run q16 = .ok (.F_RVC 0x537d) q16 := by
    rw [fetchAt c 16 (by decide) frame16 pc16]
    rfl
  have exe16 : (executeSite (.C_LI (63, r 6))).run staged16 = .ok (.Retire_Success ()) effect16 := by
    rfl
  have next16 : effect16.regs.get? .nextPC = some (relativeAddress c.p.base 18) := by
    simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeSite).run q16 = .ok true q18 :=
    retire_compressed executeSite 0x537d (.C_LI (63, r 6))
      (relativeAddress c.p.base 16) (relativeAddress c.p.base 18) pc16 fetch16
      (decode16 q16 (zca_of_frame frame16 c.misa)) exe16 next16
  have trace16 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q18 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 16, none, none)) (by
      simp only [observeAt, pc16, bind, Option.bind]
      rw [relativeDelta]
      simp [staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step16 h

  let staged18 := put q18 .nextPC ((relativeAddress c.p.base 18) + 4#64)
  let effect18 := staged18
  let q22 := put effect18 .PC (relativeAddress c.p.base 22)
  have sf18 : ProtectedFrame c.footprint c.p.entry staged18 :=
    frameSet c frame18 .nextPC _ (by simp [ScratchRegister])
  have ef18 : ProtectedFrame c.footprint c.p.entry effect18 := sf18
  have frame22 : ProtectedFrame c.footprint c.p.entry q22 :=
    frameSet c ef18 .PC _ (by simp [ScratchRegister])
  have pc22 : q22.regs.get? .PC = some (relativeAddress c.p.base 22) := read_put _ .PC _
  have fetch18 : (fetch ()).run q18 = .ok (.F_Base 0x00629d63) q18 := by
    rw [fetchAt c 18 (by decide) frame18 pc18]
    simp only [highHalf, show 18 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe18 : (executeSite (.BTYPE (26, r 6, r 5, .BNE))).run staged18 = .ok (.Retire_Success ()) effect18 := by
    have hfirst : staged18.regs.get? .x5 = some ((before c).first) := by simp [staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rfirst : (rX_bits (r 5)).run staged18 = .ok ((before c).first) staged18 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged18 .x5 _ hfirst]
    have hone : staged18.regs.get? .x6 = some (unset) := by simp [staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rone : (rX_bits (r 6)).run staged18 = .ok (unset) staged18 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged18 .x6 _ hone]
    change (execute_BTYPE 26 (r 6) (r 5) .BNE).run staged18 = _
    simp only [execute_BTYPE, run_bind, rfirst, rone, init, bne_self_eq_false, Bool.false_eq_true, if_false, run_pure]
    rfl
  have next18 : effect18.regs.get? .nextPC = some (relativeAddress c.p.base 22) := by
    simp [effect18, staged18, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step18 : (retireFetched executeSite).run q18 = .ok true q22 :=
    retire_base executeSite 0x00629d63 (.BTYPE (26, r 6, r 5, .BNE))
      (relativeAddress c.p.base 18) (relativeAddress c.p.base 22) pc18 fetch18
      (decode18 q18 (landingDisabled c frame18)) exe18 next18
  have trace18 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q22 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 18, none, none)) (by
      simp only [observeAt, pc18, bind, Option.bind]
      rw [relativeDelta]
      simp [staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step18 h

  let staged22 := put q22 .nextPC ((relativeAddress c.p.base 22) + 4#64)
  let effect22 := put staged22 .x5 (now c)
  let q26 := put effect22 .PC (relativeAddress c.p.base 26)
  have sf22 : ProtectedFrame c.footprint c.p.entry staged22 :=
    frameSet c frame22 .nextPC _ (by simp [ScratchRegister])
  have ef22 : ProtectedFrame c.footprint c.p.entry effect22 :=
    frameSet c sf22 .x5 _ (by simp [ScratchRegister])
  have frame26 : ProtectedFrame c.footprint c.p.entry q26 :=
    frameSet c ef22 .PC _ (by simp [ScratchRegister])
  have pc26 : q26.regs.get? .PC = some (relativeAddress c.p.base 26) := read_put _ .PC _
  have fetch22 : (fetch ()).run q22 = .ok (.F_Base 0x0006b283) q22 := by
    rw [fetchAt c 22 (by decide) frame22 pc22]
    simp only [highHalf, show 22 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe22 : (executeSite (.LOAD (0, r 13, r 5, false, 8))).run staged22 = .ok (.Retire_Success ()) effect22 := by
    have hsrc : staged22.regs.get? .x13 = some (c.p.nowPtr) := by simp [staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 13)).run staged22 = .ok (c.p.nowPtr) staged22 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged22 .x13 _ hsrc]
    have access := readMapped c (r 13) (c.p.nowPtr) 0 (c.p.nowPtr) (by simp)
      (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (c.nowExtent.1) sf22 (unchangedReadOnly c sf22 (Or.inr (Or.inr (Or.inl rfl)))) rsrc
    change (execute_LOAD 0 (r 13) (r 5) false 8).run staged22 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged22 = .ok () staged22 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next22 : effect22.regs.get? .nextPC = some (relativeAddress c.p.base 26) := by
    simp [effect22, staged22, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step22 : (retireFetched executeSite).run q22 = .ok true q26 :=
    retire_base executeSite 0x0006b283 (.LOAD (0, r 13, r 5, false, 8))
      (relativeAddress c.p.base 22) (relativeAddress c.p.base 26) pc22 fetch22
      (decode22 q22 (landingDisabled c frame22)) exe22 next22
  have trace22 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q26 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 22, some (c.p.nowPtr, 8), none)) (by
      simp only [observeAt, pc22, bind, Option.bind]
      rw [relativeDelta]
      simp [staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step22 h

  let staged26 := put q26 .nextPC ((relativeAddress c.p.base 26) + 4#64)
  let effect26 := patchWord staged26 (c.physical firstOffset) (now c)
  let q30 := put effect26 .PC (relativeAddress c.p.base 30)
  have sf26 : ProtectedFrame c.footprint c.p.entry staged26 :=
    frameSet c frame26 .nextPC _ (by simp [ScratchRegister])
  have ef26 : ProtectedFrame c.footprint c.p.entry effect26 :=
    frameStore c sf26 _ _ (by simp [firstOffset])
  have frame30 : ProtectedFrame c.footprint c.p.entry q30 :=
    frameSet c ef26 .PC _ (by simp [ScratchRegister])
  have pc30 : q30.regs.get? .PC = some (relativeAddress c.p.base 30) := read_put _ .PC _
  have fetch26 : (fetch ()).run q26 = .ok (.F_Base 0x02573023) q26 := by
    rw [fetchAt c 26 (by decide) frame26 pc26]
    simp only [highHalf, show 26 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe26 : (executeSite (.STORE (32, r 5, r 14, 8))).run staged26 = .ok (.Retire_Success ()) effect26 := by
    have hsrc : staged26.regs.get? .x5 = some (now c) := by simp [staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 5)).run staged26 = .ok (now c) staged26 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged26 .x5 _ hsrc]
    change (execute_STORE 32 (r 5) (r 14) 8).run staged26 = _
    exact writeMapped c 5 32 firstOffset (now c) (by simp [firstOffset])
      (by simp [latestOffset,firstOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2288 c.stateExtent.1 (by decide))
      sf26 (by simp [staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next26 : effect26.regs.get? .nextPC = some (relativeAddress c.p.base 30) := by
    simp [effect26, staged26, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step26 : (retireFetched executeSite).run q26 = .ok true q30 :=
    retire_base executeSite 0x02573023 (.STORE (32, r 5, r 14, 8))
      (relativeAddress c.p.base 26) (relativeAddress c.p.base 30) pc26 fetch26
      (decode26 q26 (landingDisabled c frame26)) exe26 next26
  have trace26 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q30 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 26, none, some (c.p.conn + firstOffset, 8))) (by
      simp only [observeAt, pc26, bind, Option.bind]
      rw [relativeDelta]
      simp [staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step26 h

  let staged30 := put q30 .nextPC ((relativeAddress c.p.base 30) + 2#64)
  let effect30 := patchWord staged30 (c.physical minimumOffset) (latest c)
  let q32 := put effect30 .PC (relativeAddress c.p.base 32)
  have sf30 : ProtectedFrame c.footprint c.p.entry staged30 :=
    frameSet c frame30 .nextPC _ (by simp [ScratchRegister])
  have ef30 : ProtectedFrame c.footprint c.p.entry effect30 :=
    frameStore c sf30 _ _ (by simp [minimumOffset])
  have frame32 : ProtectedFrame c.footprint c.p.entry q32 :=
    frameSet c ef30 .PC _ (by simp [ScratchRegister])
  have pc32 : q32.regs.get? .PC = some (relativeAddress c.p.base 32) := read_put _ .PC _
  have fetch30 : (fetch ()).run q30 = .ok (.F_RVC 0xe70c) q30 := by
    rw [fetchAt c 30 (by decide) frame30 pc30]
    rfl
  have exe30 : (executeSite (.C_SD (1, cr 6, cr 3))).run staged30 = .ok (.Retire_Success ()) effect30 := by
    have hsrc : staged30.regs.get? .x11 = some (latest c) := by simp [staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged30 = .ok (latest c) staged30 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged30 .x11 _ hsrc]
    change (execute_STORE 8 (r 11) (r 14) 8).run staged30 = _
    exact writeMapped c 11 8 minimumOffset (latest c) (by simp [minimumOffset])
      (by simp [latestOffset,minimumOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2264 c.stateExtent.1 (by decide))
      sf30 (by simp [staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next30 : effect30.regs.get? .nextPC = some (relativeAddress c.p.base 32) := by
    simp [effect30, staged30, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step30 : (retireFetched executeSite).run q30 = .ok true q32 :=
    retire_compressed executeSite 0xe70c (.C_SD (1, cr 6, cr 3))
      (relativeAddress c.p.base 30) (relativeAddress c.p.base 32) pc30 fetch30
      (decode30 q30 (zca_of_frame frame30 c.misa)) exe30 next30
  have trace30 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q32 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 30, none, some (c.p.conn + minimumOffset, 8))) (by
      simp only [observeAt, pc30, bind, Option.bind]
      rw [relativeDelta]
      simp [staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step30 h

  let staged32 := put q32 .nextPC ((relativeAddress c.p.base 32) + 2#64)
  let effect32 := patchWord staged32 (c.physical smoothedOffset) (latest c)
  let q34 := put effect32 .PC (relativeAddress c.p.base 34)
  have sf32 : ProtectedFrame c.footprint c.p.entry staged32 :=
    frameSet c frame32 .nextPC _ (by simp [ScratchRegister])
  have ef32 : ProtectedFrame c.footprint c.p.entry effect32 :=
    frameStore c sf32 _ _ (by simp [smoothedOffset])
  have frame34 : ProtectedFrame c.footprint c.p.entry q34 :=
    frameSet c ef32 .PC _ (by simp [ScratchRegister])
  have pc34 : q34.regs.get? .PC = some (relativeAddress c.p.base 34) := read_put _ .PC _
  have fetch32 : (fetch ()).run q32 = .ok (.F_RVC 0xeb0c) q32 := by
    rw [fetchAt c 32 (by decide) frame32 pc32]
    rfl
  have exe32 : (executeSite (.C_SD (2, cr 6, cr 3))).run staged32 = .ok (.Retire_Success ()) effect32 := by
    have hsrc : staged32.regs.get? .x11 = some (latest c) := by simp [staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged32 = .ok (latest c) staged32 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged32 .x11 _ hsrc]
    change (execute_STORE 16 (r 11) (r 14) 8).run staged32 = _
    exact writeMapped c 11 16 smoothedOffset (latest c) (by simp [smoothedOffset])
      (by simp [latestOffset,smoothedOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2272 c.stateExtent.1 (by decide))
      sf32 (by simp [staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next32 : effect32.regs.get? .nextPC = some (relativeAddress c.p.base 34) := by
    simp [effect32, staged32, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step32 : (retireFetched executeSite).run q32 = .ok true q34 :=
    retire_compressed executeSite 0xeb0c (.C_SD (2, cr 6, cr 3))
      (relativeAddress c.p.base 32) (relativeAddress c.p.base 34) pc32 fetch32
      (decode32 q32 (zca_of_frame frame32 c.misa)) exe32 next32
  have trace32 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q34 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 32, none, some (c.p.conn + smoothedOffset, 8))) (by
      simp only [observeAt, pc32, bind, Option.bind]
      rw [relativeDelta]
      simp [staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step32 h

  let staged34 := put q34 .nextPC ((relativeAddress c.p.base 34) + 4#64)
  let effect34 := put staged34 .x5 (latest c >>> (1 : Nat))
  let q38 := put effect34 .PC (relativeAddress c.p.base 38)
  have sf34 : ProtectedFrame c.footprint c.p.entry staged34 :=
    frameSet c frame34 .nextPC _ (by simp [ScratchRegister])
  have ef34 : ProtectedFrame c.footprint c.p.entry effect34 :=
    frameSet c sf34 .x5 _ (by simp [ScratchRegister])
  have frame38 : ProtectedFrame c.footprint c.p.entry q38 :=
    frameSet c ef34 .PC _ (by simp [ScratchRegister])
  have pc38 : q38.regs.get? .PC = some (relativeAddress c.p.base 38) := read_put _ .PC _
  have fetch34 : (fetch ()).run q34 = .ok (.F_Base 0x0015d293) q34 := by
    rw [fetchAt c 34 (by decide) frame34 pc34]
    simp only [highHalf, show 34 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe34 : (executeSite (.SHIFTIOP (1, r 11, r 5, .SRLI))).run staged34 = .ok (.Retire_Success ()) effect34 := by
    have hsrc : staged34.regs.get? .x11 = some (latest c) := by simp [staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged34 = .ok (latest c) staged34 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged34 .x11 _ hsrc]
    change (execute_SHIFTIOP 1 (r 11) (r 5) .SRLI).run staged34 = _
    simp only [execute_SHIFTIOP, run_bind, rsrc, run_pure]
    rfl
  have next34 : effect34.regs.get? .nextPC = some (relativeAddress c.p.base 38) := by
    simp [effect34, staged34, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step34 : (retireFetched executeSite).run q34 = .ok true q38 :=
    retire_base executeSite 0x0015d293 (.SHIFTIOP (1, r 11, r 5, .SRLI))
      (relativeAddress c.p.base 34) (relativeAddress c.p.base 38) pc34 fetch34
      (decode34 q34 (landingDisabled c frame34)) exe34 next34
  have trace34 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q38 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 34, none, none)) (by
      simp only [observeAt, pc34, bind, Option.bind]
      rw [relativeDelta]
      simp [staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step34 h

  let staged38 := put q38 .nextPC ((relativeAddress c.p.base 38) + 4#64)
  let effect38 := patchWord staged38 (c.physical varianceOffset) (latest c >>> (1 : Nat))
  let q42 := put effect38 .PC (relativeAddress c.p.base 42)
  have sf38 : ProtectedFrame c.footprint c.p.entry staged38 :=
    frameSet c frame38 .nextPC _ (by simp [ScratchRegister])
  have ef38 : ProtectedFrame c.footprint c.p.entry effect38 :=
    frameStore c sf38 _ _ (by simp [varianceOffset])
  have frame42 : ProtectedFrame c.footprint c.p.entry q42 :=
    frameSet c ef38 .PC _ (by simp [ScratchRegister])
  have pc42 : q42.regs.get? .PC = some (relativeAddress c.p.base 42) := read_put _ .PC _
  have fetch38 : (fetch ()).run q38 = .ok (.F_Base 0x00573c23) q38 := by
    rw [fetchAt c 38 (by decide) frame38 pc38]
    simp only [highHalf, show 38 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe38 : (executeSite (.STORE (24, r 5, r 14, 8))).run staged38 = .ok (.Retire_Success ()) effect38 := by
    have hsrc : staged38.regs.get? .x5 = some (latest c >>> (1 : Nat)) := by simp [staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 5)).run staged38 = .ok (latest c >>> (1 : Nat)) staged38 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged38 .x5 _ hsrc]
    change (execute_STORE 24 (r 5) (r 14) 8).run staged38 = _
    exact writeMapped c 5 24 varianceOffset (latest c >>> (1 : Nat)) (by simp [varianceOffset])
      (by simp [latestOffset,varianceOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2280 c.stateExtent.1 (by decide))
      sf38 (by simp [staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next38 : effect38.regs.get? .nextPC = some (relativeAddress c.p.base 42) := by
    simp [effect38, staged38, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step38 : (retireFetched executeSite).run q38 = .ok true q42 :=
    retire_base executeSite 0x00573c23 (.STORE (24, r 5, r 14, 8))
      (relativeAddress c.p.base 38) (relativeAddress c.p.base 42) pc38 fetch38
      (decode38 q38 (landingDisabled c frame38)) exe38 next38
  have trace38 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q42 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 38, none, some (c.p.conn + varianceOffset, 8))) (by
      simp only [observeAt, pc38, bind, Option.bind]
      rw [relativeDelta]
      simp [staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step38 h

  let staged42 := put q42 .nextPC ((relativeAddress c.p.base 42) + 2#64)
  let effect42 := put staged42 .nextPC (relativeAddress c.p.base 178)
  let q178 := put effect42 .PC (relativeAddress c.p.base 178)
  have sf42 : ProtectedFrame c.footprint c.p.entry staged42 :=
    frameSet c frame42 .nextPC _ (by simp [ScratchRegister])
  have ef42 : ProtectedFrame c.footprint c.p.entry effect42 :=
    frameSet c sf42 .nextPC _ (by simp [ScratchRegister])
  have frame178 : ProtectedFrame c.footprint c.p.entry q178 :=
    frameSet c ef42 .PC _ (by simp [ScratchRegister])
  have pc178 : q178.regs.get? .PC = some (relativeAddress c.p.base 178) := read_put _ .PC _
  have fetch42 : (fetch ()).run q42 = .ok (.F_RVC 0xa061) q42 := by
    rw [fetchAt c 42 (by decide) frame42 pc42]
    rfl
  have exe42 : (executeSite (.C_J 68)).run staged42 = .ok (.Retire_Success ()) effect42 := by
    change (execute_JAL 136 (r 0)).run staged42 = _
    have atPc : staged42.regs.get? .PC = some (relativeAddress c.p.base 42) :=
      (read_put_other _ .nextPC .PC _ (by decide)).trans pc42
    have atNext : staged42.regs.get? .nextPC = some ((relativeAddress c.p.base 42) + 2#64) := read_put _ .nextPC _
    have targetEq : (relativeAddress c.p.base 42) + sign_extend (m := 64) (136 : BitVec 21) = relativeAddress c.p.base 178 := by
      change (relativeAddress c.p.base 42) + BitVec.ofNat 64 136 = _
      rw [relativeAdvance]
    have jump := permit_jump staged42 _ (c.codeAligned 178 (by decide)) (zca_of_frame sf42 c.misa)
    simp only [execute_JAL, get_next_pc, run_bind, run_read staged42 .PC _ atPc,
      run_read staged42 .nextPC _ atNext, targetEq, jump, run_pure]
    rfl
  have next42 : effect42.regs.get? .nextPC = some (relativeAddress c.p.base 178) := by
    simp [effect42, staged42, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step42 : (retireFetched executeSite).run q42 = .ok true q178 :=
    retire_compressed executeSite 0xa061 (.C_J 68)
      (relativeAddress c.p.base 42) (relativeAddress c.p.base 178) pc42 fetch42
      (decode42 q42 (zca_of_frame frame42 c.misa)) exe42 next42
  have trace42 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q178 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 42, none, none)) (by
      simp only [observeAt, pc42, bind, Option.bind]
      rw [relativeDelta]
      simp [staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step42 h

  let staged178 := put q178 .nextPC ((relativeAddress c.p.base 178) + 2#64)
  let effect178 := put staged178 .x10 (0)
  let q180 := put effect178 .PC (relativeAddress c.p.base 180)
  have sf178 : ProtectedFrame c.footprint c.p.entry staged178 :=
    frameSet c frame178 .nextPC _ (by simp [ScratchRegister])
  have ef178 : ProtectedFrame c.footprint c.p.entry effect178 :=
    frameSet c sf178 .x10 _ (by simp [ScratchRegister])
  have frame180 : ProtectedFrame c.footprint c.p.entry q180 :=
    frameSet c ef178 .PC _ (by simp [ScratchRegister])
  have pc180 : q180.regs.get? .PC = some (relativeAddress c.p.base 180) := read_put _ .PC _
  have fetch178 : (fetch ()).run q178 = .ok (.F_RVC 0x4501) q178 := by
    rw [fetchAt c 178 (by decide) frame178 pc178]
    rfl
  have exe178 : (executeSite (.C_LI (0, r 10))).run staged178 = .ok (.Retire_Success ()) effect178 := by
    rfl
  have next178 : effect178.regs.get? .nextPC = some (relativeAddress c.p.base 180) := by
    simp [effect178, staged178, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step178 : (retireFetched executeSite).run q178 = .ok true q180 :=
    retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
      (relativeAddress c.p.base 178) (relativeAddress c.p.base 180) pc178 fetch178
      (decode178 q178 (zca_of_frame frame178 c.misa)) exe178 next178
  have trace178 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q180 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 178, none, none)) (by
      simp only [observeAt, pc178, bind, Option.bind]
      rw [relativeDelta]
      simp [staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step178 h

  let staged180 := put q180 .nextPC ((relativeAddress c.p.base 180) + 2#64)
  let effect180 := put staged180 .nextPC (c.p.target)
  let q182 := put effect180 .PC (c.p.target)
  have sf180 : ProtectedFrame c.footprint c.p.entry staged180 :=
    frameSet c frame180 .nextPC _ (by simp [ScratchRegister])
  have ef180 : ProtectedFrame c.footprint c.p.entry effect180 :=
    frameSet c sf180 .nextPC _ (by simp [ScratchRegister])
  have frame182 : ProtectedFrame c.footprint c.p.entry q182 :=
    frameSet c ef180 .PC _ (by simp [ScratchRegister])
  have pc182 : q182.regs.get? .PC = some (c.p.target) := read_put _ .PC _
  have fetch180 : (fetch ()).run q180 = .ok (.F_RVC 0x8082) q180 := by
    rw [fetchAt c 180 (by decide) frame180 pc180]
    rfl
  have exe180 : (executeSite (.C_JR (r 1))).run staged180 = .ok (.Retire_Success ()) effect180 := by
    apply run_link_return staged180 _ _ (by simp [staged180, q180, effect178, staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) (read_put _ .nextPC _)
      c.target (zca_of_frame sf180 c.misa) (landingDisabled c sf180)
  have next180 : effect180.regs.get? .nextPC = some (c.p.target) := by
    simp [effect180, staged180, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step180 : (retireFetched executeSite).run q180 = .ok true q182 :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1))
      (relativeAddress c.p.base 180) (c.p.target) pc180 fetch180
      (decode180 q180 (zca_of_frame frame180 c.misa)) exe180 next180
  have trace180 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q182 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 180, none, none)) (by
      simp only [observeAt, pc180, bind, Option.bind]
      rw [relativeDelta]
      simp [staged180, q180, effect178, staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step180 h
  have keptstaged0 : RetainsRegs c.p.entry staged0 := (RetainsRegs.refl c.p.entry).set .nextPC ((relativeAddress c.p.base 0) + 2#64)
  have kepteffect0 : RetainsRegs c.p.entry effect0 := keptstaged0.set .x11 (latest c)
  have keptq2 : RetainsRegs c.p.entry q2 := kepteffect0.set .PC (relativeAddress c.p.base 2)
  have keptstaged2 : RetainsRegs c.p.entry staged2 := keptq2.set .nextPC ((relativeAddress c.p.base 2) + 2#64)
  have kepteffect2 : RetainsRegs c.p.entry effect2 := keptstaged2.set .x14 (4096)
  have keptq4 : RetainsRegs c.p.entry q4 := kepteffect2.set .PC (relativeAddress c.p.base 4)
  have keptstaged4 : RetainsRegs c.p.entry staged4 := keptq4.set .nextPC ((relativeAddress c.p.base 4) + 4#64)
  have kepteffect4 : RetainsRegs c.p.entry effect4 := keptstaged4.set .x14 (latestOffset)
  have keptq8 : RetainsRegs c.p.entry q8 := kepteffect4.set .PC (relativeAddress c.p.base 8)
  have keptstaged8 : RetainsRegs c.p.entry staged8 := keptq8.set .nextPC ((relativeAddress c.p.base 8) + 2#64)
  have kepteffect8 : RetainsRegs c.p.entry effect8 := keptstaged8.set .x14 (c.p.conn + latestOffset)
  have keptq10 : RetainsRegs c.p.entry q10 := kepteffect8.set .PC (relativeAddress c.p.base 10)
  have keptstaged10 : RetainsRegs c.p.entry staged10 := keptq10.set .nextPC ((relativeAddress c.p.base 10) + 2#64)
  have kepteffect10 : RetainsRegs c.p.entry effect10 := keptstaged10.wordStore (c.physical latestOffset) (latest c)
  have keptq12 : RetainsRegs c.p.entry q12 := kepteffect10.set .PC (relativeAddress c.p.base 12)
  have keptstaged12 : RetainsRegs c.p.entry staged12 := keptq12.set .nextPC ((relativeAddress c.p.base 12) + 4#64)
  have kepteffect12 : RetainsRegs c.p.entry effect12 := keptstaged12.set .x5 ((before c).first)
  have keptq16 : RetainsRegs c.p.entry q16 := kepteffect12.set .PC (relativeAddress c.p.base 16)
  have keptstaged16 : RetainsRegs c.p.entry staged16 := keptq16.set .nextPC ((relativeAddress c.p.base 16) + 2#64)
  have kepteffect16 : RetainsRegs c.p.entry effect16 := keptstaged16.set .x6 (unset)
  have keptq18 : RetainsRegs c.p.entry q18 := kepteffect16.set .PC (relativeAddress c.p.base 18)
  have keptstaged18 : RetainsRegs c.p.entry staged18 := keptq18.set .nextPC ((relativeAddress c.p.base 18) + 4#64)
  have keptq22 : RetainsRegs c.p.entry q22 := keptstaged18.set .PC (relativeAddress c.p.base 22)
  have keptstaged22 : RetainsRegs c.p.entry staged22 := keptq22.set .nextPC ((relativeAddress c.p.base 22) + 4#64)
  have kepteffect22 : RetainsRegs c.p.entry effect22 := keptstaged22.set .x5 (now c)
  have keptq26 : RetainsRegs c.p.entry q26 := kepteffect22.set .PC (relativeAddress c.p.base 26)
  have keptstaged26 : RetainsRegs c.p.entry staged26 := keptq26.set .nextPC ((relativeAddress c.p.base 26) + 4#64)
  have kepteffect26 : RetainsRegs c.p.entry effect26 := keptstaged26.wordStore (c.physical firstOffset) (now c)
  have keptq30 : RetainsRegs c.p.entry q30 := kepteffect26.set .PC (relativeAddress c.p.base 30)
  have keptstaged30 : RetainsRegs c.p.entry staged30 := keptq30.set .nextPC ((relativeAddress c.p.base 30) + 2#64)
  have kepteffect30 : RetainsRegs c.p.entry effect30 := keptstaged30.wordStore (c.physical minimumOffset) (latest c)
  have keptq32 : RetainsRegs c.p.entry q32 := kepteffect30.set .PC (relativeAddress c.p.base 32)
  have keptstaged32 : RetainsRegs c.p.entry staged32 := keptq32.set .nextPC ((relativeAddress c.p.base 32) + 2#64)
  have kepteffect32 : RetainsRegs c.p.entry effect32 := keptstaged32.wordStore (c.physical smoothedOffset) (latest c)
  have keptq34 : RetainsRegs c.p.entry q34 := kepteffect32.set .PC (relativeAddress c.p.base 34)
  have keptstaged34 : RetainsRegs c.p.entry staged34 := keptq34.set .nextPC ((relativeAddress c.p.base 34) + 4#64)
  have kepteffect34 : RetainsRegs c.p.entry effect34 := keptstaged34.set .x5 (latest c >>> (1 : Nat))
  have keptq38 : RetainsRegs c.p.entry q38 := kepteffect34.set .PC (relativeAddress c.p.base 38)
  have keptstaged38 : RetainsRegs c.p.entry staged38 := keptq38.set .nextPC ((relativeAddress c.p.base 38) + 4#64)
  have kepteffect38 : RetainsRegs c.p.entry effect38 := keptstaged38.wordStore (c.physical varianceOffset) (latest c >>> (1 : Nat))
  have keptq42 : RetainsRegs c.p.entry q42 := kepteffect38.set .PC (relativeAddress c.p.base 42)
  have keptstaged42 : RetainsRegs c.p.entry staged42 := keptq42.set .nextPC ((relativeAddress c.p.base 42) + 2#64)
  have kepteffect42 : RetainsRegs c.p.entry effect42 := keptstaged42.set .nextPC (relativeAddress c.p.base 178)
  have keptq178 : RetainsRegs c.p.entry q178 := kepteffect42.set .PC (relativeAddress c.p.base 178)
  have keptstaged178 : RetainsRegs c.p.entry staged178 := keptq178.set .nextPC ((relativeAddress c.p.base 178) + 2#64)
  have kepteffect178 : RetainsRegs c.p.entry effect178 := keptstaged178.set .x10 (0)
  have keptq180 : RetainsRegs c.p.entry q180 := kepteffect178.set .PC (relativeAddress c.p.base 180)
  have keptstaged180 : RetainsRegs c.p.entry staged180 := keptq180.set .nextPC ((relativeAddress c.p.base 180) + 2#64)
  have kepteffect180 : RetainsRegs c.p.entry effect180 := keptstaged180.set .nextPC (c.p.target)
  have keptq182 : RetainsRegs c.p.entry q182 := kepteffect180.set .PC (c.p.target)
  refine ⟨q182, keptq182, ?_, ?_, ?_, ?_⟩
  · simpa only [expectedTrace, init, if_pos, List.cons_append, List.nil_append] using
      trace0 (trace2 (trace4 (trace8 (trace10 (trace12 (trace16 (trace18 (trace22 (trace26 (trace30 (trace32 (trace34 (trace38 (trace42 (trace178 (trace180 (Fetched.done q182)))))))))))))))))
  · rw [referenceMemory, Quic.RTTSample.firstEstimate _ _ _ _ _ _ init]
    have addrOff (off : Word) : c.p.conn + off - c.p.conn = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [writeEstimate, init, decide_true, if_true, addrOff]
    simp only [q182, effect180, staged180, q180, effect178, staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, putMem]
    repeat apply patchMemCongr
    rfl
  · refine ⟨pc182, ?_, ?_⟩
    · simp [q182, effect180, staged180, q180, effect178, staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, status]
    · intro reg hp hn a b d clock off h5 h6 h15 h16 h17
      simp only [q182, effect180, staged180, q180, effect178, staged178, q178, effect42, staged42, q42, effect38, staged38, q38, effect34, staged34, q34, effect32, staged32, q32, effect30, staged30, q30, effect26, staged26, q26, effect22, staged22, q22, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs,
        read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
        read_put_other _ .x10 reg _ a, read_put_other _ .x11 reg _ b,
        read_put_other _ .x14 reg _ off, read_put_other _ .x5 reg _ h5, read_put_other _ .x6 reg _ h6]
  · simp [expectedTrace, init]

#print axioms initializesKeeping

private theorem pushTrace {base : Word} {s t u : RAMMachine} {a b : List TraceEvent}
    (first : Fetched base s a t) (later : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction first with
  | done => exact later
  | next observe fetched rest ih => exact .next observe fetched (ih later)

private def readEvent (c : Context) (off : Nat) (address : Word) : TraceEvent :=
  (relativeAddress c.p.base off, some (address, 8), none)

private def writeEvent (c : Context) (off : Nat) (address : Word) : TraceEvent :=
  (relativeAddress c.p.base off, none, some (address, 8))

private def pureEvent (c : Context) (off : Nat) : TraceEvent :=
  (relativeAddress c.p.base off, none, none)

private theorem repeatedStart (c : Context) (later : (before c).first ≠ unset) :
    ∃ t, RetainsRegs c.p.entry t ∧ Fetched c.p.base c.p.entry
        [readEvent c 0 c.p.latestPtr, pureEvent c 2, pureEvent c 4, pureEvent c 8,
         writeEvent c 10 (c.p.conn + latestOffset), readEvent c 12 (c.p.conn + firstOffset),
         pureEvent c 16, pureEvent c 18] t ∧
      ProtectedFrame c.footprint c.p.entry t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 44) ∧
      t.regs.get? .x10 = some c.p.conn ∧ t.regs.get? .x11 = some (latest c) ∧
      t.regs.get? .x12 = some c.p.delayPtr ∧ t.regs.get? .x14 = some (c.p.conn + latestOffset) ∧
      t.mem = (patchWord c.p.entry (c.physical latestOffset) (latest c)).mem ∧
      (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x14 →
        t.regs.get? reg = c.p.entry.regs.get? reg) := by
  let q0 := c.p.entry
  have frame0 : ProtectedFrame c.footprint c.p.entry q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (relativeAddress c.p.base 0) := by
    simpa [q0, relativeAddress] using c.pc

  let staged0 := put q0 .nextPC ((relativeAddress c.p.base 0) + 2#64)
  let effect0 := put staged0 .x11 (latest c)
  let q2 := put effect0 .PC (relativeAddress c.p.base 2)
  have sf0 : ProtectedFrame c.footprint c.p.entry staged0 :=
    frameSet c frame0 .nextPC _ (by simp [ScratchRegister])
  have ef0 : ProtectedFrame c.footprint c.p.entry effect0 :=
    frameSet c sf0 .x11 _ (by simp [ScratchRegister])
  have frame2 : ProtectedFrame c.footprint c.p.entry q2 :=
    frameSet c ef0 .PC _ (by simp [ScratchRegister])
  have pc2 : q2.regs.get? .PC = some (relativeAddress c.p.base 2) := read_put _ .PC _
  have fetch0 : (fetch ()).run q0 = .ok (.F_RVC 0x618c) q0 := by
    rw [fetchAt c 0 (by decide) frame0 pc0]
    rfl
  have exe0 : (executeSite (.C_LD (0, cr 3, cr 3))).run staged0 = .ok (.Retire_Success ()) effect0 := by
    have hsrc : staged0.regs.get? .x11 = some (c.p.latestPtr) := by simp [staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged0 = .ok (c.p.latestPtr) staged0 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged0 .x11 _ hsrc]
    have access := readMapped c (r 11) (c.p.latestPtr) 0 (c.p.latestPtr) (by simp)
      (Or.inl (Or.inl rfl)) (c.latestExtent.1) sf0 (unchangedReadOnly c sf0 (Or.inl rfl)) rsrc
    change (execute_LOAD 0 (r 11) (r 11) false 8).run staged0 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged0 = .ok () staged0 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next0 : effect0.regs.get? .nextPC = some (relativeAddress c.p.base 2) := by
    simp [effect0, staged0, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeSite).run q0 = .ok true q2 :=
    retire_compressed executeSite 0x618c (.C_LD (0, cr 3, cr 3))
      (relativeAddress c.p.base 0) (relativeAddress c.p.base 2) pc0 fetch0
      (decode0 q0 (zca_of_frame frame0 c.misa)) exe0 next0
  have trace0 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q2 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 0, some (c.p.latestPtr, 8), none)) (by
      simp only [observeAt, pc0, bind, Option.bind]
      rw [relativeDelta]
      simp [staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step0 h

  let staged2 := put q2 .nextPC ((relativeAddress c.p.base 2) + 2#64)
  let effect2 := put staged2 .x14 (4096)
  let q4 := put effect2 .PC (relativeAddress c.p.base 4)
  have sf2 : ProtectedFrame c.footprint c.p.entry staged2 :=
    frameSet c frame2 .nextPC _ (by simp [ScratchRegister])
  have ef2 : ProtectedFrame c.footprint c.p.entry effect2 :=
    frameSet c sf2 .x14 _ (by simp [ScratchRegister])
  have frame4 : ProtectedFrame c.footprint c.p.entry q4 :=
    frameSet c ef2 .PC _ (by simp [ScratchRegister])
  have pc4 : q4.regs.get? .PC = some (relativeAddress c.p.base 4) := read_put _ .PC _
  have fetch2 : (fetch ()).run q2 = .ok (.F_RVC 0x6705) q2 := by
    rw [fetchAt c 2 (by decide) frame2 pc2]
    rfl
  have exe2 : (executeSite (.C_LUI (1, r 14))).run staged2 = .ok (.Retire_Success ()) effect2 := by
    rfl
  have next2 : effect2.regs.get? .nextPC = some (relativeAddress c.p.base 4) := by
    simp [effect2, staged2, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeSite).run q2 = .ok true q4 :=
    retire_compressed executeSite 0x6705 (.C_LUI (1, r 14))
      (relativeAddress c.p.base 2) (relativeAddress c.p.base 4) pc2 fetch2
      (decode2 q2 (zca_of_frame frame2 c.misa)) exe2 next2
  have trace2 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q4 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 2, none, none)) (by
      simp only [observeAt, pc2, bind, Option.bind]
      rw [relativeDelta]
      simp [staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step2 h

  let staged4 := put q4 .nextPC ((relativeAddress c.p.base 4) + 4#64)
  let effect4 := put staged4 .x14 (latestOffset)
  let q8 := put effect4 .PC (relativeAddress c.p.base 8)
  have sf4 : ProtectedFrame c.footprint c.p.entry staged4 :=
    frameSet c frame4 .nextPC _ (by simp [ScratchRegister])
  have ef4 : ProtectedFrame c.footprint c.p.entry effect4 :=
    frameSet c sf4 .x14 _ (by simp [ScratchRegister])
  have frame8 : ProtectedFrame c.footprint c.p.entry q8 :=
    frameSet c ef4 .PC _ (by simp [ScratchRegister])
  have pc8 : q8.regs.get? .PC = some (relativeAddress c.p.base 8) := read_put _ .PC _
  have fetch4 : (fetch ()).run q4 = .ok (.F_Base 0x8d070713) q4 := by
    rw [fetchAt c 4 (by decide) frame4 pc4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe4 : (executeSite (.ITYPE (2256, r 14, r 14, .ADDI))).run staged4 = .ok (.Retire_Success ()) effect4 := by
    have hsrc : staged4.regs.get? .x14 = some (4096) := by simp [staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 14)).run staged4 = .ok (4096) staged4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged4 .x14 _ hsrc]
    change (execute_ITYPE 2256 (r 14) (r 14) .ADDI).run staged4 = _
    simp only [execute_ITYPE, run_bind, rsrc, run_pure]
    rfl
  have next4 : effect4.regs.get? .nextPC = some (relativeAddress c.p.base 8) := by
    simp [effect4, staged4, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step4 : (retireFetched executeSite).run q4 = .ok true q8 :=
    retire_base executeSite 0x8d070713 (.ITYPE (2256, r 14, r 14, .ADDI))
      (relativeAddress c.p.base 4) (relativeAddress c.p.base 8) pc4 fetch4
      (decode4 q4 (landingDisabled c frame4)) exe4 next4
  have trace4 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q8 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 4, none, none)) (by
      simp only [observeAt, pc4, bind, Option.bind]
      rw [relativeDelta]
      simp [staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step4 h

  let staged8 := put q8 .nextPC ((relativeAddress c.p.base 8) + 2#64)
  let effect8 := put staged8 .x14 (c.p.conn + latestOffset)
  let q10 := put effect8 .PC (relativeAddress c.p.base 10)
  have sf8 : ProtectedFrame c.footprint c.p.entry staged8 :=
    frameSet c frame8 .nextPC _ (by simp [ScratchRegister])
  have ef8 : ProtectedFrame c.footprint c.p.entry effect8 :=
    frameSet c sf8 .x14 _ (by simp [ScratchRegister])
  have frame10 : ProtectedFrame c.footprint c.p.entry q10 :=
    frameSet c ef8 .PC _ (by simp [ScratchRegister])
  have pc10 : q10.regs.get? .PC = some (relativeAddress c.p.base 10) := read_put _ .PC _
  have fetch8 : (fetch ()).run q8 = .ok (.F_RVC 0x972a) q8 := by
    rw [fetchAt c 8 (by decide) frame8 pc8]
    rfl
  have exe8 : (executeSite (.C_ADD (r 14, r 10))).run staged8 = .ok (.Retire_Success ()) effect8 := by
    have hdst : staged8.regs.get? .x14 = some (latestOffset) := by simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rdst : (rX_bits (r 14)).run staged8 = .ok (latestOffset) staged8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged8 .x14 _ hdst]
    have hsrc : staged8.regs.get? .x10 = some (c.p.conn) := by simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 10)).run staged8 = .ok (c.p.conn) staged8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged8 .x10 _ hsrc]
    change (execute_RTYPE (r 10) (r 14) (r 14) .ADD).run staged8 = _
    simp only [execute_RTYPE, run_bind, rdst, rsrc, run_pure]
    change (wX_bits (r 14) (latestOffset + c.p.conn) >>= fun _ => pure RETIRE_SUCCESS).run staged8 = _
    rw [BitVec.add_comm latestOffset]
    rfl
  have next8 : effect8.regs.get? .nextPC = some (relativeAddress c.p.base 10) := by
    simp [effect8, staged8, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step8 : (retireFetched executeSite).run q8 = .ok true q10 :=
    retire_compressed executeSite 0x972a (.C_ADD (r 14, r 10))
      (relativeAddress c.p.base 8) (relativeAddress c.p.base 10) pc8 fetch8
      (decode8 q8 (zca_of_frame frame8 c.misa)) exe8 next8
  have trace8 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q10 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 8, none, none)) (by
      simp only [observeAt, pc8, bind, Option.bind]
      rw [relativeDelta]
      simp [staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step8 h

  let staged10 := put q10 .nextPC ((relativeAddress c.p.base 10) + 2#64)
  let effect10 := patchWord staged10 (c.physical latestOffset) (latest c)
  let q12 := put effect10 .PC (relativeAddress c.p.base 12)
  have sf10 : ProtectedFrame c.footprint c.p.entry staged10 :=
    frameSet c frame10 .nextPC _ (by simp [ScratchRegister])
  have ef10 : ProtectedFrame c.footprint c.p.entry effect10 :=
    frameStore c sf10 _ _ (by simp [latestOffset])
  have frame12 : ProtectedFrame c.footprint c.p.entry q12 :=
    frameSet c ef10 .PC _ (by simp [ScratchRegister])
  have pc12 : q12.regs.get? .PC = some (relativeAddress c.p.base 12) := read_put _ .PC _
  have fetch10 : (fetch ()).run q10 = .ok (.F_RVC 0xe30c) q10 := by
    rw [fetchAt c 10 (by decide) frame10 pc10]
    rfl
  have exe10 : (executeSite (.C_SD (0, cr 6, cr 3))).run staged10 = .ok (.Retire_Success ()) effect10 := by
    have hsrc : staged10.regs.get? .x11 = some (latest c) := by simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 11)).run staged10 = .ok (latest c) staged10 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged10 .x11 _ hsrc]
    change (execute_STORE 0 (r 11) (r 14) 8).run staged10 = _
    exact writeMapped c 11 0 latestOffset (latest c) (by simp [latestOffset])
      (by simp [latestOffset,latestOffset,BitVec.add_assoc] <;> rfl) (alignedOffset _ 2256 c.stateExtent.1 (by decide))
      sf10 (by simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]) rsrc
  have next10 : effect10.regs.get? .nextPC = some (relativeAddress c.p.base 12) := by
    simp [effect10, staged10, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step10 : (retireFetched executeSite).run q10 = .ok true q12 :=
    retire_compressed executeSite 0xe30c (.C_SD (0, cr 6, cr 3))
      (relativeAddress c.p.base 10) (relativeAddress c.p.base 12) pc10 fetch10
      (decode10 q10 (zca_of_frame frame10 c.misa)) exe10 next10
  have trace10 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q12 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 10, none, some (c.p.conn + latestOffset, 8))) (by
      simp only [observeAt, pc10, bind, Option.bind]
      rw [relativeDelta]
      simp [staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step10 h

  let staged12 := put q12 .nextPC ((relativeAddress c.p.base 12) + 4#64)
  let effect12 := put staged12 .x5 ((before c).first)
  let q16 := put effect12 .PC (relativeAddress c.p.base 16)
  have sf12 : ProtectedFrame c.footprint c.p.entry staged12 :=
    frameSet c frame12 .nextPC _ (by simp [ScratchRegister])
  have ef12 : ProtectedFrame c.footprint c.p.entry effect12 :=
    frameSet c sf12 .x5 _ (by simp [ScratchRegister])
  have frame16 : ProtectedFrame c.footprint c.p.entry q16 :=
    frameSet c ef12 .PC _ (by simp [ScratchRegister])
  have pc16 : q16.regs.get? .PC = some (relativeAddress c.p.base 16) := read_put _ .PC _
  have fetch12 : (fetch ()).run q12 = .ok (.F_Base 0x02073283) q12 := by
    rw [fetchAt c 12 (by decide) frame12 pc12]
    simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe12 : (executeSite (.LOAD (32, r 14, r 5, false, 8))).run staged12 = .ok (.Retire_Success ()) effect12 := by
    have hsrc : staged12.regs.get? .x14 = some (c.p.conn + latestOffset) := by simp [staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra]
    have rsrc : (rX_bits (r 14)).run staged12 = .ok (c.p.conn + latestOffset) staged12 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged12 .x14 _ hsrc]
    have access := readMapped c (r 14) (c.p.conn + latestOffset) 32 (c.p.conn + firstOffset) (by simp [latestOffset, firstOffset, BitVec.add_assoc])
      (Or.inr (Or.inl rfl)) (alignedOffset _ 2288 c.stateExtent.1 (by decide)) sf12 (by
        rw [c.firstBacking]
        apply unchangedOfMem (t := effect10) rfl
        exact unchangedAfterStore c (by right; left; rfl) (Or.inl rfl) (by decide)
          (fun _ _ => rfl)) rsrc
    change (execute_LOAD 32 (r 14) (r 5) false 8).run staged12 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged12 = .ok () staged12 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next12 : effect12.regs.get? .nextPC = some (relativeAddress c.p.base 16) := by
    simp [effect12, staged12, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step12 : (retireFetched executeSite).run q12 = .ok true q16 :=
    retire_base executeSite 0x02073283 (.LOAD (32, r 14, r 5, false, 8))
      (relativeAddress c.p.base 12) (relativeAddress c.p.base 16) pc12 fetch12
      (decode12 q12 (landingDisabled c frame12)) exe12 next12
  have trace12 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q16 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 12, some (c.p.conn + firstOffset, 8), none)) (by
      simp only [observeAt, pc12, bind, Option.bind]
      rw [relativeDelta]
      simp [staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step12 h

  let staged16 := put q16 .nextPC ((relativeAddress c.p.base 16) + 2#64)
  let effect16 := put staged16 .x6 (unset)
  let q18 := put effect16 .PC (relativeAddress c.p.base 18)
  have sf16 : ProtectedFrame c.footprint c.p.entry staged16 :=
    frameSet c frame16 .nextPC _ (by simp [ScratchRegister])
  have ef16 : ProtectedFrame c.footprint c.p.entry effect16 :=
    frameSet c sf16 .x6 _ (by simp [ScratchRegister])
  have frame18 : ProtectedFrame c.footprint c.p.entry q18 :=
    frameSet c ef16 .PC _ (by simp [ScratchRegister])
  have pc18 : q18.regs.get? .PC = some (relativeAddress c.p.base 18) := read_put _ .PC _
  have fetch16 : (fetch ()).run q16 = .ok (.F_RVC 0x537d) q16 := by
    rw [fetchAt c 16 (by decide) frame16 pc16]
    rfl
  have exe16 : (executeSite (.C_LI (63, r 6))).run staged16 = .ok (.Retire_Success ()) effect16 := by
    rfl
  have next16 : effect16.regs.get? .nextPC = some (relativeAddress c.p.base 18) := by
    simp [effect16, staged16, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeSite).run q16 = .ok true q18 :=
    retire_compressed executeSite 0x537d (.C_LI (63, r 6))
      (relativeAddress c.p.base 16) (relativeAddress c.p.base 18) pc16 fetch16
      (decode16 q16 (zca_of_frame frame16 c.misa)) exe16 next16
  have trace16 {tail : List TraceEvent} {u : RAMMachine} (h : Fetched c.p.base q18 tail u) :=
    Fetched.next (head := (relativeAddress c.p.base 16, none, none)) (by
      simp only [observeAt, pc16, bind, Option.bind]
      rw [relativeDelta]
      simp [staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn, c.latest, c.clock, c.pc, c.ra, latestOffset, firstOffset, minimumOffset, smoothedOffset, varianceOffset, BitVec.add_assoc]) step16 h


  let staged18 := put q18 .nextPC (relativeAddress c.p.base 18 + 4#64)
  let effect18 := put staged18 .nextPC (relativeAddress c.p.base 44)
  let q44 := put effect18 .PC (relativeAddress c.p.base 44)
  have sf18 := frameSet c frame18 .nextPC ((relativeAddress c.p.base 18) + 4#64) (by simp [ScratchRegister])
  have ef18 := frameSet c sf18 .nextPC (relativeAddress c.p.base 44) (by simp [ScratchRegister])
  have frame44 := frameSet c ef18 .PC (relativeAddress c.p.base 44) (by simp [ScratchRegister])
  have fetch18 : (fetch ()).run q18 = .ok (.F_Base 0x00629d63) q18 := by
    rw [fetchAt c 18 (by decide) frame18 pc18]
    simp only [highHalf, show 18 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe18 : (executeSite (.BTYPE (26, r 6, r 5, .BNE))).run staged18 = .ok (.Retire_Success ()) effect18 := by
    have hfirst : staged18.regs.get? .x5 = some (before c).first := by
      simp [staged18, q18, effect16, staged16, q16, q12, effect12, effect10, staged12, staged10,
        patchRegs, put, Std.ExtDHashMap.get?_insert]
    have hnone : staged18.regs.get? .x6 = some unset := by
      simp [staged18, q18, effect16, staged16, put, Std.ExtDHashMap.get?_insert]
    have reads : (rX_bits (r 5)).run staged18 = .ok (before c).first staged18 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged18 .x5 _ hfirst]
    have readn : (rX_bits (r 6)).run staged18 = .ok unset staged18 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged18 .x6 _ hnone]
    have atPC : staged18.regs.get? .PC = some (relativeAddress c.p.base 18) :=
      (read_put_other _ .nextPC .PC _ (by decide)).trans pc18
    have atTarget : relativeAddress c.p.base 18 + sign_extend (m := 64) (26 : BitVec 13) =
        relativeAddress c.p.base 44 := by
      change relativeAddress c.p.base 18 + BitVec.ofNat 64 26 = _
      rw [relativeAdvance]
    have jump := permit_jump staged18 _ (c.codeAligned 44 (by decide)) (zca_of_frame sf18 c.misa)
    change (execute_BTYPE 26 (r 6) (r 5) .BNE).run staged18 = _
    simp only [execute_BTYPE, run_bind, reads, readn, run_pure, bne_iff_ne, decide_eq_true_eq,
      if_pos later, run_read staged18 .PC _ atPC, atTarget, jump]
    try rfl
  have pc44 : q44.regs.get? .PC = some (relativeAddress c.p.base 44) := read_put _ .PC _
  have next18 : effect18.regs.get? .nextPC = some (relativeAddress c.p.base 44) := read_put _ .nextPC _
  have step18 : (retireFetched executeSite).run q18 = .ok true q44 :=
    retire_base executeSite 0x00629d63 (.BTYPE (26, r 6, r 5, .BNE)) _ _ pc18 fetch18
      (decode18 q18 (landingDisabled c frame18)) exe18 next18
  have trace18 : Fetched c.p.base q18 [pureEvent c 18] q44 := by
    apply Fetched.next _ step18 (.done _)
    simp only [observeAt, pc18, bind, Option.bind, relativeDelta, pureEvent]
    rfl
  have keptstaged0 : RetainsRegs c.p.entry staged0 := (RetainsRegs.refl c.p.entry).set .nextPC ((relativeAddress c.p.base 0) + 2#64)
  have kepteffect0 : RetainsRegs c.p.entry effect0 := keptstaged0.set .x11 (latest c)
  have keptq2 : RetainsRegs c.p.entry q2 := kepteffect0.set .PC (relativeAddress c.p.base 2)
  have keptstaged2 : RetainsRegs c.p.entry staged2 := keptq2.set .nextPC ((relativeAddress c.p.base 2) + 2#64)
  have kepteffect2 : RetainsRegs c.p.entry effect2 := keptstaged2.set .x14 (4096)
  have keptq4 : RetainsRegs c.p.entry q4 := kepteffect2.set .PC (relativeAddress c.p.base 4)
  have keptstaged4 : RetainsRegs c.p.entry staged4 := keptq4.set .nextPC ((relativeAddress c.p.base 4) + 4#64)
  have kepteffect4 : RetainsRegs c.p.entry effect4 := keptstaged4.set .x14 (latestOffset)
  have keptq8 : RetainsRegs c.p.entry q8 := kepteffect4.set .PC (relativeAddress c.p.base 8)
  have keptstaged8 : RetainsRegs c.p.entry staged8 := keptq8.set .nextPC ((relativeAddress c.p.base 8) + 2#64)
  have kepteffect8 : RetainsRegs c.p.entry effect8 := keptstaged8.set .x14 (c.p.conn + latestOffset)
  have keptq10 : RetainsRegs c.p.entry q10 := kepteffect8.set .PC (relativeAddress c.p.base 10)
  have keptstaged10 : RetainsRegs c.p.entry staged10 := keptq10.set .nextPC ((relativeAddress c.p.base 10) + 2#64)
  have kepteffect10 : RetainsRegs c.p.entry effect10 := keptstaged10.wordStore (c.physical latestOffset) (latest c)
  have keptq12 : RetainsRegs c.p.entry q12 := kepteffect10.set .PC (relativeAddress c.p.base 12)
  have keptstaged12 : RetainsRegs c.p.entry staged12 := keptq12.set .nextPC ((relativeAddress c.p.base 12) + 4#64)
  have kepteffect12 : RetainsRegs c.p.entry effect12 := keptstaged12.set .x5 ((before c).first)
  have keptq16 : RetainsRegs c.p.entry q16 := kepteffect12.set .PC (relativeAddress c.p.base 16)
  have keptstaged16 : RetainsRegs c.p.entry staged16 := keptq16.set .nextPC ((relativeAddress c.p.base 16) + 2#64)
  have kepteffect16 : RetainsRegs c.p.entry effect16 := keptstaged16.set .x6 (unset)
  have keptq18 : RetainsRegs c.p.entry q18 := kepteffect16.set .PC (relativeAddress c.p.base 18)
  have keptstaged18 : RetainsRegs c.p.entry staged18 := keptq18.set .nextPC (relativeAddress c.p.base 18 + 4#64)
  have kepteffect18 : RetainsRegs c.p.entry effect18 := keptstaged18.set .nextPC (relativeAddress c.p.base 44)
  have keptq44 : RetainsRegs c.p.entry q44 := kepteffect18.set .PC (relativeAddress c.p.base 44)
  refine ⟨q44, keptq44, ?_, frame44, pc44, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact trace0 (trace2 (trace4 (trace8 (trace10 (trace12 (trace16 trace18))))))
  · simp [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.conn]
  · simp [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert]
  · simp [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert, c.delay]
  · simp [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs, put, Std.ExtDHashMap.get?_insert]
  · simp only [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, putMem]
    apply patchMemCongr
    rfl
  · intro reg hp hn h5 h6 h11 h14
    simp only [q44, effect18, staged18, q18, effect16, staged16, q16, effect12, staged12, q12, effect10, staged10, q10, effect8, staged8, q8, effect4, staged4, q4, effect2, staged2, q2, effect0, staged0, q0, patchRegs,
      read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
      read_put_other _ .x5 reg _ h5, read_put_other _ .x6 reg _ h6,
      read_put_other _ .x11 reg _ h11, read_put_other _ .x14 reg _ h14]

private theorem bgeuEffect (c : Context) {s : RAMMachine} (left right : Word)
    (imm : BitVec 13) (rs1 rs2 : BitVec 5) (off target : Nat)
    (atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (lhs : (rX_bits (r rs1)).run s = .ok left s)
    (rhs : (rX_bits (r rs2)).run s = .ok right s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ offsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BGEU).run s = .ok (.Retire_Success ())
      (if left.toNat < right.toNat then s else put s .nextPC (relativeAddress c.p.base target)) := by
  have jump := permit_jump s _ (c.codeAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, lhs, rhs, run_pure, run_read s .PC _ atPC, dest, jump]
  by_cases h : left.toNat < right.toNat
  · have hn : ¬ right.toNat ≤ left.toNat := by omega
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, hn, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]
  · have hn : right.toNat ≤ left.toNat := by omega
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, hn, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]

private theorem bltuEffect (c : Context) {s : RAMMachine} (left right : Word)
    (imm : BitVec 13) (rs1 rs2 : BitVec 5) (off target : Nat)
    (atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (lhs : (rX_bits (r rs1)).run s = .ok left s)
    (rhs : (rX_bits (r rs2)).run s = .ok right s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ offsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BLTU).run s = .ok (.Retire_Success ())
      (if left.toNat < right.toNat then put s .nextPC (relativeAddress c.p.base target) else s) := by
  have jump := permit_jump s _ (c.codeAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, lhs, rhs, run_pure, run_read s .PC _ atPC, dest, jump]
  by_cases h : left.toNat < right.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]

private theorem branchOffset (c : Context) (off count : Nat) (imm : BitVec 13)
    (positive : sign_extend (m := 64) imm = BitVec.ofNat 64 count) :
    relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base (off + count) := by
  rw [positive, relativeAdvance]

private theorem fetchedSite {c : Context} {s t : RAMMachine} (off : Nat) (event : TraceEvent)
    (_atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (obs : observeAt c.p.base s = some event)
    (step : (retireFetched executeSite).run s = .ok true t) :
    Fetched c.p.base s [event] t :=
  Fetched.next obs step (.done _)

private abbrev keep3 (s t : RAMMachine) (r a b d : Register) :=
  r ≠ a → r ≠ b → r ≠ d → t.regs.get? r = s.regs.get? r

private theorem repeatedMinimum (c : Context) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 44))
    (sample : s.regs.get? .x11 = some (latest c))
    (base : s.regs.get? .x14 = some (c.p.conn + latestOffset))
    (unchanged : WordUnchanged c.p.entry s (c.physical minimumOffset)) :
    let low := minWord (latest c) (before c).minimum
    ∃ t, RetainsRegs s t ∧ Fetched c.p.base s ([readEvent c 44 (c.p.conn + minimumOffset), pureEvent c 48] ++
      (if (latest c).toNat < (before c).minimum.toNat then [pureEvent c 52] else []) ++
      [writeEvent c 54 (c.p.conn + minimumOffset)]) t ∧
      ProtectedFrame c.footprint c.p.entry t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 58) ∧
      t.regs.get? .x5 = some low ∧
      t.mem = (patchWord s (c.physical minimumOffset) low).mem ∧
      ∀ reg, keep3 s t reg .PC .nextPC .x5 := by
  let old := (before c).minimum
  let low := minWord (latest c) old
  let staged44 := put s .nextPC (relativeAddress c.p.base 44 + 4#64)
  let effect44 := put staged44 .x5 old
  let q48 := put effect44 .PC (relativeAddress c.p.base 48)
  have sf44 := frameSet c frame .nextPC ((relativeAddress c.p.base 44) + 4#64) (by simp [ScratchRegister])
  have fr48 := frameSet c (frameSet c sf44 .x5 old (by simp [ScratchRegister])) .PC
    (relativeAddress c.p.base 48) (by simp [ScratchRegister])
  have pc48 : q48.regs.get? .PC = some (relativeAddress c.p.base 48) := read_put _ .PC _
  have fetch44 : (fetch ()).run s = .ok (.F_Base 0x00873283) s := by
    rw [fetchAt c 44 (by decide) frame pc]
    simp only [highHalf, show 44 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have load44 : (executeSite (.LOAD (8, r 14, r 5, false, 8))).run staged44 =
      .ok (.Retire_Success ()) effect44 := by
    have atReg : staged44.regs.get? .x14 = some (c.p.conn + latestOffset) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans base
    have read : (rX_bits (r 14)).run staged44 = .ok (c.p.conn + latestOffset) staged44 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged44 .x14 _ atReg]
    have address : c.p.conn + latestOffset + 8 = c.p.conn + minimumOffset := by
      simp [latestOffset, minimumOffset, BitVec.add_assoc]
    have access := readMapped c (r 14) _ 8 _ address (Or.inr (Or.inr (Or.inl rfl)))
      (alignedOffset _ 2264 c.stateExtent.1 (by decide)) sf44
      (by simpa only [c.minimumBacking] using unchangedOfMem (s := staged44) rfl unchanged) read
    change (execute_LOAD 8 (r 14) (r 5) false 8).run staged44 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged44 = .ok () staged44 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next44 : effect44.regs.get? .nextPC = some (relativeAddress c.p.base 48) := by
    simp [effect44, staged44, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have f44 : Fetched c.p.base s [readEvent c 44 (c.p.conn + minimumOffset)] q48 := by
    apply fetchedSite 44 _ pc
    · simp only [observeAt, pc, bind, Option.bind, relativeDelta, readEvent]
      simp [base, latestOffset, minimumOffset, BitVec.add_assoc]
    · exact retire_base executeSite 0x00873283 (.LOAD (8, r 14, r 5, false, 8)) _ _ pc fetch44
        (decode44 s (landingDisabled c frame)) load44 next44
  have f48State (reg) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (h5 : reg ≠ .x5) :
      q48.regs.get? reg = s.regs.get? reg := by
    simp only [q48,effect44,staged44,read_put_other _ .PC reg _ hp,
      read_put_other _ .nextPC reg _ hn,read_put_other _ .x5 reg _ h5]
  let staged48 := put q48 .nextPC (relativeAddress c.p.base 48 + 4#64)
  have sf48 := frameSet c fr48 .nextPC ((relativeAddress c.p.base 48) + 4#64) (by simp [ScratchRegister])
  let effect48skip := put staged48 .nextPC (relativeAddress c.p.base 54)
  let q52 := put staged48 .PC (relativeAddress c.p.base 52)
  let q54skip := put effect48skip .PC (relativeAddress c.p.base 54)
  let staged52 := put q52 .nextPC (relativeAddress c.p.base 52 + 2#64)
  let effect52 := put staged52 .x5 (latest c)
  let q54move := put effect52 .PC (relativeAddress c.p.base 54)
  let q54 := if (latest c).toNat < old.toNat then q54move else q54skip
  have pc54 : q54.regs.get? .PC = some (relativeAddress c.p.base 54) := by
    by_cases h : (latest c).toNat < old.toNat <;> simp [q54,h,q54move,q54skip,read_put]
  have fr52 := frameSet c sf48 .PC (relativeAddress c.p.base 52) (by simp [ScratchRegister])
  have sf52 := frameSet c fr52 .nextPC ((relativeAddress c.p.base 52) + 2#64) (by simp [ScratchRegister])
  have fr54 : ProtectedFrame c.footprint c.p.entry q54 := by
    by_cases h : (latest c).toNat < old.toNat
    · simp only [q54,h,if_true]
      exact frameSet c (frameSet c sf52 .x5 (latest c) (by simp [ScratchRegister])) .PC _ (by simp [ScratchRegister])
    · simp only [q54,h,if_false]
      exact frameSet c (frameSet c sf48 .nextPC _ (by simp [ScratchRegister])) .PC _ (by simp [ScratchRegister])
  have keep54 (reg) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (h5 : reg ≠ .x5) :
      q54.regs.get? reg = s.regs.get? reg := by
    by_cases h : (latest c).toNat < old.toNat <;> simp only [q54,h,if_true,if_false,q54move,q54skip,effect52,
      staged52,q52,effect48skip,staged48,read_put_other _ .PC reg _ hp,read_put_other _ .nextPC reg _ hn,
      read_put_other _ .x5 reg _ h5,f48State reg hp hn h5]
  have low54 : q54.regs.get? .x5 = some low := by
    by_cases h : (latest c).toNat < old.toNat <;>
      simp [q54, h, low, minWord, q54move, q54skip, effect52, effect48skip, staged48,
        q48, effect44, put, Std.ExtDHashMap.get?_insert]
  have mem54 : q54.mem = s.mem := by
    by_cases h : (latest c).toNat < old.toNat <;> simp [q54,h,q54move,q54skip,effect52,staged52,q52,
      effect48skip,staged48,q48,effect44,staged44,putMem]
  have fetch48 : (fetch ()).run q48 = .ok (.F_Base 0x0055f363) q48 := by
    rw [fetchAt c 48 (by decide) fr48 pc48]
    simp only [highHalf, show 48 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe48 : (executeSite (.BTYPE (6, r 5, r 11, .BGEU))).run staged48 = .ok (.Retire_Success ())
      (if (latest c).toNat < old.toNat then staged48 else effect48skip) := by
    have src : staged48.regs.get? .x11 = some (latest c) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans
        ((f48State .x11 (by decide) (by decide) (by decide)).trans sample)
    have other : staged48.regs.get? .x5 = some old := by
      simp [staged48,q48,effect44,put,Std.ExtDHashMap.get?_insert]
    have r1 : (rX_bits (r 11)).run staged48 = .ok (latest c) staged48 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged48 .x11 _ src]
    have r2 : (rX_bits (r 5)).run staged48 = .ok old staged48 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged48 .x5 _ other]
    exact bgeuEffect c _ _ 6 11 5 48 54 ((read_put_other _ .nextPC .PC _ (by decide)).trans pc48)
      r1 r2 (branchOffset c 48 6 6 rfl) (by decide) sf48
  have ob48 : observeAt c.p.base q48 = some (pureEvent c 48) := by
    simp only [observeAt,pc48,bind,Option.bind,relativeDelta,pureEvent]
    rfl
  have f48 : Fetched c.p.base q48 ([pureEvent c 48] ++
      if (latest c).toNat < old.toNat then [pureEvent c 52] else []) q54 := by
    by_cases h : (latest c).toNat < old.toNat
    · simp only [q54, h, if_true]
      have a : Fetched c.p.base q48 [pureEvent c 48] q52 := by
        refine fetchedSite 48 _ pc48 ob48 ?_
        exact retire_base executeSite 0x0055f363 (.BTYPE (6,r 5,r 11,.BGEU)) _ _ pc48 fetch48
          (decode48 q48 (landingDisabled c fr48)) (by simpa only [h, if_true] using exe48)
          (by simp [staged48,put,Std.ExtDHashMap.get?_insert,relativeAdvance])
      have pc52 : q52.regs.get? .PC = some (relativeAddress c.p.base 52) := read_put _ .PC _
      have fetch52 : (fetch ()).run q52 = .ok (.F_RVC 0x82ae) q52 := by
        rw [fetchAt c 52 (by decide) fr52 pc52]
        rfl
      have exe52 : (executeSite (.C_MV (r 5,r 11))).run staged52 = .ok (.Retire_Success ()) effect52 := by
        have src : staged52.regs.get? .x11 = some (latest c) := by
          simp [staged52,q52,staged48,put,Std.ExtDHashMap.get?_insert,
            f48State .x11 (by decide) (by decide) (by decide),sample]
        have read : (rX_bits (r 11)).run staged52 = .ok (latest c) staged52 := by
          simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged52 .x11 _ src]
        have zero : (rX_bits (r 0)).run staged52 = .ok 0 staged52 := rfl
        change (execute_RTYPE (r 11) (r 0) (r 5) .ADD).run staged52 = _
        simp only [execute_RTYPE, run_bind, read, zero, run_pure]
        change (wX_bits (r 5) (0#64 + latest c) >>= fun _ => pure RETIRE_SUCCESS).run staged52 = _
        rw [BitVec.zero_add]
        rfl
      have next52 : effect52.regs.get? .nextPC = some (relativeAddress c.p.base 54) := by
        simp [effect52,staged52,put,Std.ExtDHashMap.get?_insert,relativeAdvance]
      have b : Fetched c.p.base q52 [pureEvent c 52] q54move := by
        apply fetchedSite 52 _ pc52
        · simp only [observeAt,pc52,bind,Option.bind,relativeDelta,pureEvent]
          rfl
        · exact retire_compressed executeSite 0x82ae (.C_MV (r 5,r 11)) _ _ pc52 fetch52
            (decode52 q52 (zca_of_frame fr52 c.misa)) exe52 next52
      exact pushTrace a b
    · simp only [q54, h, if_false]
      refine fetchedSite 48 _ pc48 ob48 ?_
      exact retire_base executeSite 0x0055f363 (.BTYPE (6,r 5,r 11,.BGEU)) _ _ pc48 fetch48
        (decode48 q48 (landingDisabled c fr48)) (by simpa only [h, if_false] using exe48) (read_put _ .nextPC _)
  let staged54 := put q54 .nextPC (relativeAddress c.p.base 54 + 4#64)
  let effect54 := patchWord staged54 (c.physical minimumOffset) low
  let q58 := put effect54 .PC (relativeAddress c.p.base 58)
  have sf54 := frameSet c fr54 .nextPC ((relativeAddress c.p.base 54) + 4#64) (by simp [ScratchRegister])
  have fr58 := frameSet c (frameStore c sf54 minimumOffset low (by simp)) .PC
    (relativeAddress c.p.base 58) (by simp [ScratchRegister])
  have fetch54 : (fetch ()).run q54 = .ok (.F_Base 0x00573423) q54 := by
    rw [fetchAt c 54 (by decide) fr54 pc54]
    simp only [highHalf, show 54 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have base54 : q54.regs.get? .x14 = some (c.p.conn + latestOffset) :=
    (keep54 .x14 (by decide) (by decide) (by decide)).trans base
  have store54 : (executeSite (.STORE (8,r 5,r 14,8))).run staged54 = .ok (.Retire_Success ()) effect54 := by
    have src : staged54.regs.get? .x5 = some low :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans low54
    have read : (rX_bits (r 5)).run staged54 = .ok low staged54 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged54 .x5 _ src]
    exact writeMapped c 5 8 minimumOffset low (by simp)
      (by simp [latestOffset,minimumOffset,BitVec.add_assoc] <;> rfl)
      (alignedOffset _ 2264 c.stateExtent.1 (by decide)) sf54
      ((read_put_other _ .nextPC .x14 _ (by decide)).trans base54) read
  have next54 : effect54.regs.get? .nextPC = some (relativeAddress c.p.base 58) := by
    simp [effect54,staged54,patchRegs,put,Std.ExtDHashMap.get?_insert,relativeAdvance]
  have f54 : Fetched c.p.base q54 [writeEvent c 54 (c.p.conn + minimumOffset)] q58 := by
    apply fetchedSite 54 _ pc54
    · simp only [observeAt,pc54,bind,Option.bind,relativeDelta,writeEvent]
      simp [base54, latestOffset,minimumOffset,BitVec.add_assoc]
    · exact retire_base executeSite 0x00573423 (.STORE (8,r 5,r 14,8)) _ _ pc54 fetch54
        (decode54 q54 (landingDisabled c fr54)) store54 next54
  have keptstaged44 : RetainsRegs s staged44 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 44 + 4#64)
  have kepteffect44 : RetainsRegs s effect44 := keptstaged44.set .x5 old
  have keptq48 : RetainsRegs s q48 := kepteffect44.set .PC (relativeAddress c.p.base 48)
  have keptstaged48 : RetainsRegs s staged48 := keptq48.set .nextPC (relativeAddress c.p.base 48 + 4#64)
  have keptq52 : RetainsRegs s q52 := keptstaged48.set .PC (relativeAddress c.p.base 52)
  have keptstaged52 : RetainsRegs s staged52 := keptq52.set .nextPC (relativeAddress c.p.base 52 + 2#64)
  have kepteffect52 : RetainsRegs s effect52 := keptstaged52.set .x5 (latest c)
  have keptq54move : RetainsRegs s q54move := kepteffect52.set .PC (relativeAddress c.p.base 54)
  have kepteffect48skip : RetainsRegs s effect48skip := keptstaged48.set .nextPC (relativeAddress c.p.base 54)
  have keptq54skip : RetainsRegs s q54skip := kepteffect48skip.set .PC (relativeAddress c.p.base 54)
  have keptq54 : RetainsRegs s q54 := retainsChoice keptq54move keptq54skip
  have keptstaged54 : RetainsRegs s staged54 := keptq54.set .nextPC (relativeAddress c.p.base 54 + 4#64)
  have kepteffect54 : RetainsRegs s effect54 := keptstaged54.wordStore (c.physical minimumOffset) low
  have keptq58 : RetainsRegs s q58 := kepteffect54.set .PC (relativeAddress c.p.base 58)
  refine ⟨q58, keptq58, ?_, fr58, read_put _ .PC _, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using pushTrace f44 (pushTrace f48 f54)
  · simp [q58,effect54,staged54,patchRegs,put,Std.ExtDHashMap.get?_insert,low54,low,old]
  · simp only [q58,effect54,staged54,putMem]
    exact patchMemCongr _ _ mem54
  · intro reg hp hn h5
    simp only [q58,effect54,staged54,patchRegs,read_put_other _ .PC reg _ hp,
      read_put_other _ .nextPC reg _ hn,keep54 reg hp hn h5]


private theorem repeatedWeights (c : Context) (s : RAMMachine) (adjusted delta : Word)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 110))
    (base : s.regs.get? .x14 = some (c.p.conn + latestOffset))
    (ra : s.regs.get? .x1 = some c.p.target)
    (rsAdjust : s.regs.get? .x11 = some adjusted)
    (rsOld : s.regs.get? .x15 = some (before c).smoothed)
    (rsDelta : s.regs.get? .x16 = some delta)
    (unchanged : WordUnchanged c.p.entry s (c.physical varianceOffset)) :
    let variance := weighted 2 3 (before c).variance delta
    let smooth := weighted 3 7 (before c).smoothed adjusted
    ∃ t, RetainsRegs s t ∧ Fetched c.p.base s ([readEvent c 110 (c.p.conn + varianceOffset)] ++
        [114, 118, 122, 126, 128, 132, 136, 140].map (pureEvent c) ++
        [writeEvent c 144 (c.p.conn + varianceOffset)] ++
        [148, 152, 156, 160, 162, 164, 166, 170].map (pureEvent c) ++
        [writeEvent c 174 (c.p.conn + smoothedOffset), pureEvent c 178, pureEvent c 180]) t ∧
      t.mem = (patchWord (patchWord s (c.physical varianceOffset) variance) (c.physical smoothedOffset) smooth).mem ∧
      t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some status ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → t.regs.get? reg = s.regs.get? reg := by
  let variance0 := (before c).variance
  let old := (before c).smoothed
  let varA := variance0 >>> (2 : Nat)
  let varB := variance0 - varA
  let varC := varB + (delta >>> (2 : Nat))
  let vLo := variance0 &&& 3
  let dLo := delta &&& 3
  let vBorrow : Word := if dLo.toNat < vLo.toNat then 1 else 0
  let variance := weighted 2 3 variance0 delta
  let smoothA := old >>> (3 : Nat)
  let smoothB := old - smoothA
  let smoothC := smoothB + (adjusted >>> (3 : Nat))
  let sLo := old &&& 7
  let aLo := adjusted &&& 7
  let sBorrow : Word := if aLo.toNat < sLo.toNat then 1 else 0
  let smooth := weighted 3 7 old adjusted
  let q110 := s

  let staged110 := put q110 .nextPC (relativeAddress c.p.base 110 + 4#64)
  let effect110 := put staged110 .x17 (variance0)

  let q114 := put effect110 .PC (relativeAddress c.p.base 114)
  have sf110 := frameSet c frame .nextPC (relativeAddress c.p.base 110 + 4#64) (by simp [ScratchRegister])
  have ef110 := frameSet c sf110 .x17 (variance0) (by simp [ScratchRegister])
  have fr114 := frameSet c ef110 .PC (relativeAddress c.p.base 114) (by simp [ScratchRegister])
  have pc114 : q114.regs.get? .PC = some (relativeAddress c.p.base 114) := read_put _ .PC _
  have fetch110 : (fetch ()).run q110 = .ok (.F_Base 0x01873883) q110 := by
    rw [fetchAt c 110 (by decide) frame pc]
    simp only [highHalf, show 110 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe110 : (executeSite (.LOAD (24, r 14, r 17, false, 8))).run staged110 = .ok (.Retire_Success ()) effect110 := by
    have src14 : staged110.regs.get? .x14 = some (c.p.conn + latestOffset) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans base
    have read14 : (rX_bits (r 14)).run staged110 = .ok (c.p.conn + latestOffset) staged110 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged110 .x14 _ src14]
    have access := readMapped c (r 14) (c.p.conn + latestOffset) 24 (c.p.conn + varianceOffset) (by simp [latestOffset, varianceOffset, BitVec.add_assoc])
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (alignedOffset _ 2280 c.stateExtent.1 (by decide)) sf110
      (by simpa only [c.varianceBacking] using unchangedOfMem (s := staged110) rfl unchanged) read14
    change (execute_LOAD 24 (r 14) (r 17) false 8).run staged110 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged110 = .ok () staged110 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next110 : effect110.regs.get? .nextPC = some (relativeAddress c.p.base 114) := by
    simp [effect110, staged110, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step110 : (retireFetched executeSite).run q110 = .ok true q114 :=
    retire_base executeSite 0x01873883 (.LOAD (24, r 14, r 17, false, 8))
      (relativeAddress c.p.base 110) (relativeAddress c.p.base 114) pc fetch110
      (decode110 q110 (landingDisabled c frame)) exe110 next110
  have trace110 : Fetched c.p.base q110 [(relativeAddress c.p.base 110, some (c.p.conn + varianceOffset, 8), none)] q114 := by
    apply fetchedSite 110 _ pc _ step110
    simp only [observeAt, pc, bind, Option.bind, relativeDelta]
    simp [base, latestOffset, varianceOffset, smoothedOffset, flagsOffset, delayOffset, BitVec.add_assoc]
  have known114_1 : q114.regs.get? .x1 = some (c.p.target) := by
    simpa only [q114, effect110, staged110, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x17 .x1 _ (by decide)] using ra
  have known114_11 : q114.regs.get? .x11 = some (adjusted) := by
    simpa only [q114, effect110, staged110, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x17 .x11 _ (by decide)] using rsAdjust
  have known114_14 : q114.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q114, effect110, staged110, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x17 .x14 _ (by decide)] using base
  have known114_15 : q114.regs.get? .x15 = some (old) := by
    simpa only [q114, effect110, staged110, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x17 .x15 _ (by decide)] using rsOld
  have known114_16 : q114.regs.get? .x16 = some (delta) := by
    simpa only [q114, effect110, staged110, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x17 .x16 _ (by decide)] using rsDelta
  have known114_17 : q114.regs.get? .x17 = some (variance0) := by
    simp only [q114, effect110, read_put_other _ .PC .x17 _ (by decide), read_put]

  let staged114 := put q114 .nextPC (relativeAddress c.p.base 114 + 4#64)
  let effect114 := put staged114 .x5 (varA)

  let q118 := put effect114 .PC (relativeAddress c.p.base 118)
  have sf114 := frameSet c fr114 .nextPC (relativeAddress c.p.base 114 + 4#64) (by simp [ScratchRegister])
  have ef114 := frameSet c sf114 .x5 (varA) (by simp [ScratchRegister])
  have fr118 := frameSet c ef114 .PC (relativeAddress c.p.base 118) (by simp [ScratchRegister])
  have pc118 : q118.regs.get? .PC = some (relativeAddress c.p.base 118) := read_put _ .PC _
  have fetch114 : (fetch ()).run q114 = .ok (.F_Base 0x0028d293) q114 := by
    rw [fetchAt c 114 (by decide) fr114 pc114]
    simp only [highHalf, show 114 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe114 : (executeSite (.SHIFTIOP (2, r 17, r 5, .SRLI))).run staged114 = .ok (.Retire_Success ()) effect114 := by
    have src17 : staged114.regs.get? .x17 = some (variance0) :=
      (read_put_other _ .nextPC .x17 _ (by decide)).trans known114_17
    have read17 : (rX_bits (r 17)).run staged114 = .ok (variance0) staged114 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged114 .x17 _ src17]
    change (execute_SHIFTIOP 2 (r 17) (r 5) .SRLI).run staged114 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read17]
    rfl
  have next114 : effect114.regs.get? .nextPC = some (relativeAddress c.p.base 118) := by
    simp [effect114, staged114, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step114 : (retireFetched executeSite).run q114 = .ok true q118 :=
    retire_base executeSite 0x0028d293 (.SHIFTIOP (2, r 17, r 5, .SRLI))
      (relativeAddress c.p.base 114) (relativeAddress c.p.base 118) pc114 fetch114
      (decode114 q114 (landingDisabled c fr114)) exe114 next114
  have trace114 : Fetched c.p.base q114 [(relativeAddress c.p.base 114, none, none)] q118 := by
    apply fetchedSite 114 _ pc114 _ step114
    simp only [observeAt, pc114, bind, Option.bind, relativeDelta]
    rfl
  have known118_1 : q118.regs.get? .x1 = some (c.p.target) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known114_1
  have known118_11 : q118.regs.get? .x11 = some (adjusted) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known114_11
  have known118_14 : q118.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known114_14
  have known118_15 : q118.regs.get? .x15 = some (old) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known114_15
  have known118_16 : q118.regs.get? .x16 = some (delta) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known114_16
  have known118_17 : q118.regs.get? .x17 = some (variance0) := by
    simpa only [q118, effect114, staged114, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known114_17
  have known118_5 : q118.regs.get? .x5 = some (varA) := by
    simp only [q118, effect114, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged118 := put q118 .nextPC (relativeAddress c.p.base 118 + 4#64)
  let effect118 := put staged118 .x5 (varB)

  let q122 := put effect118 .PC (relativeAddress c.p.base 122)
  have sf118 := frameSet c fr118 .nextPC (relativeAddress c.p.base 118 + 4#64) (by simp [ScratchRegister])
  have ef118 := frameSet c sf118 .x5 (varB) (by simp [ScratchRegister])
  have fr122 := frameSet c ef118 .PC (relativeAddress c.p.base 122) (by simp [ScratchRegister])
  have pc122 : q122.regs.get? .PC = some (relativeAddress c.p.base 122) := read_put _ .PC _
  have fetch118 : (fetch ()).run q118 = .ok (.F_Base 0x405882b3) q118 := by
    rw [fetchAt c 118 (by decide) fr118 pc118]
    simp only [highHalf, show 118 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe118 : (executeSite (.RTYPE (r 5, r 17, r 5, .SUB))).run staged118 = .ok (.Retire_Success ()) effect118 := by
    have src5 : staged118.regs.get? .x5 = some (varA) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known118_5
    have read5 : (rX_bits (r 5)).run staged118 = .ok (varA) staged118 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged118 .x5 _ src5]
    have src17 : staged118.regs.get? .x17 = some (variance0) :=
      (read_put_other _ .nextPC .x17 _ (by decide)).trans known118_17
    have read17 : (rX_bits (r 17)).run staged118 = .ok (variance0) staged118 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged118 .x17 _ src17]
    change (execute_RTYPE (r 5) (r 17) (r 5) .SUB).run staged118 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read17]
    rfl
  have next118 : effect118.regs.get? .nextPC = some (relativeAddress c.p.base 122) := by
    simp [effect118, staged118, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step118 : (retireFetched executeSite).run q118 = .ok true q122 :=
    retire_base executeSite 0x405882b3 (.RTYPE (r 5, r 17, r 5, .SUB))
      (relativeAddress c.p.base 118) (relativeAddress c.p.base 122) pc118 fetch118
      (decode118 q118 (landingDisabled c fr118)) exe118 next118
  have trace118 : Fetched c.p.base q118 [(relativeAddress c.p.base 118, none, none)] q122 := by
    apply fetchedSite 118 _ pc118 _ step118
    simp only [observeAt, pc118, bind, Option.bind, relativeDelta]
    rfl
  have known122_1 : q122.regs.get? .x1 = some (c.p.target) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known118_1
  have known122_11 : q122.regs.get? .x11 = some (adjusted) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known118_11
  have known122_14 : q122.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known118_14
  have known122_15 : q122.regs.get? .x15 = some (old) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known118_15
  have known122_16 : q122.regs.get? .x16 = some (delta) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known118_16
  have known122_17 : q122.regs.get? .x17 = some (variance0) := by
    simpa only [q122, effect118, staged118, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known118_17
  have known122_5 : q122.regs.get? .x5 = some (varB) := by
    simp only [q122, effect118, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged122 := put q122 .nextPC (relativeAddress c.p.base 122 + 4#64)
  let effect122 := put staged122 .x6 (delta >>> (2 : Nat))

  let q126 := put effect122 .PC (relativeAddress c.p.base 126)
  have sf122 := frameSet c fr122 .nextPC (relativeAddress c.p.base 122 + 4#64) (by simp [ScratchRegister])
  have ef122 := frameSet c sf122 .x6 (delta >>> (2 : Nat)) (by simp [ScratchRegister])
  have fr126 := frameSet c ef122 .PC (relativeAddress c.p.base 126) (by simp [ScratchRegister])
  have pc126 : q126.regs.get? .PC = some (relativeAddress c.p.base 126) := read_put _ .PC _
  have fetch122 : (fetch ()).run q122 = .ok (.F_Base 0x00285313) q122 := by
    rw [fetchAt c 122 (by decide) fr122 pc122]
    simp only [highHalf, show 122 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe122 : (executeSite (.SHIFTIOP (2, r 16, r 6, .SRLI))).run staged122 = .ok (.Retire_Success ()) effect122 := by
    have src16 : staged122.regs.get? .x16 = some (delta) :=
      (read_put_other _ .nextPC .x16 _ (by decide)).trans known122_16
    have read16 : (rX_bits (r 16)).run staged122 = .ok (delta) staged122 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged122 .x16 _ src16]
    change (execute_SHIFTIOP 2 (r 16) (r 6) .SRLI).run staged122 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read16]
    rfl
  have next122 : effect122.regs.get? .nextPC = some (relativeAddress c.p.base 126) := by
    simp [effect122, staged122, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step122 : (retireFetched executeSite).run q122 = .ok true q126 :=
    retire_base executeSite 0x00285313 (.SHIFTIOP (2, r 16, r 6, .SRLI))
      (relativeAddress c.p.base 122) (relativeAddress c.p.base 126) pc122 fetch122
      (decode122 q122 (landingDisabled c fr122)) exe122 next122
  have trace122 : Fetched c.p.base q122 [(relativeAddress c.p.base 122, none, none)] q126 := by
    apply fetchedSite 122 _ pc122 _ step122
    simp only [observeAt, pc122, bind, Option.bind, relativeDelta]
    rfl
  have known126_1 : q126.regs.get? .x1 = some (c.p.target) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x6 .x1 _ (by decide)] using known122_1
  have known126_11 : q126.regs.get? .x11 = some (adjusted) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x6 .x11 _ (by decide)] using known122_11
  have known126_14 : q126.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x6 .x14 _ (by decide)] using known122_14
  have known126_15 : q126.regs.get? .x15 = some (old) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x6 .x15 _ (by decide)] using known122_15
  have known126_16 : q126.regs.get? .x16 = some (delta) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x6 .x16 _ (by decide)] using known122_16
  have known126_17 : q126.regs.get? .x17 = some (variance0) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x6 .x17 _ (by decide)] using known122_17
  have known126_5 : q126.regs.get? .x5 = some (varB) := by
    simpa only [q126, effect122, staged122, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x6 .x5 _ (by decide)] using known122_5
  have known126_6 : q126.regs.get? .x6 = some (delta >>> (2 : Nat)) := by
    simp only [q126, effect122, read_put_other _ .PC .x6 _ (by decide), read_put]

  let staged126 := put q126 .nextPC (relativeAddress c.p.base 126 + 2#64)
  let effect126 := put staged126 .x5 (varC)

  let q128 := put effect126 .PC (relativeAddress c.p.base 128)
  have sf126 := frameSet c fr126 .nextPC (relativeAddress c.p.base 126 + 2#64) (by simp [ScratchRegister])
  have ef126 := frameSet c sf126 .x5 (varC) (by simp [ScratchRegister])
  have fr128 := frameSet c ef126 .PC (relativeAddress c.p.base 128) (by simp [ScratchRegister])
  have pc128 : q128.regs.get? .PC = some (relativeAddress c.p.base 128) := read_put _ .PC _
  have fetch126 : (fetch ()).run q126 = .ok (.F_RVC 0x929a) q126 := by
    rw [fetchAt c 126 (by decide) fr126 pc126]
    rfl
  have exe126 : (executeSite (.C_ADD (r 5, r 6))).run staged126 = .ok (.Retire_Success ()) effect126 := by
    have src5 : staged126.regs.get? .x5 = some (varB) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known126_5
    have read5 : (rX_bits (r 5)).run staged126 = .ok (varB) staged126 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged126 .x5 _ src5]
    have src6 : staged126.regs.get? .x6 = some (delta >>> (2 : Nat)) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known126_6
    have read6 : (rX_bits (r 6)).run staged126 = .ok (delta >>> (2 : Nat)) staged126 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged126 .x6 _ src6]
    change (execute_RTYPE (r 6) (r 5) (r 5) .ADD).run staged126 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read6]
    rfl
  have next126 : effect126.regs.get? .nextPC = some (relativeAddress c.p.base 128) := by
    simp [effect126, staged126, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step126 : (retireFetched executeSite).run q126 = .ok true q128 :=
    retire_compressed executeSite 0x929a (.C_ADD (r 5, r 6))
      (relativeAddress c.p.base 126) (relativeAddress c.p.base 128) pc126 fetch126
      (decode126 q126 (zca_of_frame fr126 c.misa)) exe126 next126
  have trace126 : Fetched c.p.base q126 [(relativeAddress c.p.base 126, none, none)] q128 := by
    apply fetchedSite 126 _ pc126 _ step126
    simp only [observeAt, pc126, bind, Option.bind, relativeDelta]
    rfl
  have known128_1 : q128.regs.get? .x1 = some (c.p.target) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known126_1
  have known128_11 : q128.regs.get? .x11 = some (adjusted) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known126_11
  have known128_14 : q128.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known126_14
  have known128_15 : q128.regs.get? .x15 = some (old) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known126_15
  have known128_16 : q128.regs.get? .x16 = some (delta) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known126_16
  have known128_17 : q128.regs.get? .x17 = some (variance0) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known126_17
  have known128_6 : q128.regs.get? .x6 = some (delta >>> (2 : Nat)) := by
    simpa only [q128, effect126, staged126, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known126_6
  have known128_5 : q128.regs.get? .x5 = some (varC) := by
    simp only [q128, effect126, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged128 := put q128 .nextPC (relativeAddress c.p.base 128 + 4#64)
  let effect128 := put staged128 .x17 (vLo)

  let q132 := put effect128 .PC (relativeAddress c.p.base 132)
  have sf128 := frameSet c fr128 .nextPC (relativeAddress c.p.base 128 + 4#64) (by simp [ScratchRegister])
  have ef128 := frameSet c sf128 .x17 (vLo) (by simp [ScratchRegister])
  have fr132 := frameSet c ef128 .PC (relativeAddress c.p.base 132) (by simp [ScratchRegister])
  have pc132 : q132.regs.get? .PC = some (relativeAddress c.p.base 132) := read_put _ .PC _
  have fetch128 : (fetch ()).run q128 = .ok (.F_Base 0x0038f893) q128 := by
    rw [fetchAt c 128 (by decide) fr128 pc128]
    simp only [highHalf, show 128 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe128 : (executeSite (.ITYPE (3, r 17, r 17, .ANDI))).run staged128 = .ok (.Retire_Success ()) effect128 := by
    have src17 : staged128.regs.get? .x17 = some (variance0) :=
      (read_put_other _ .nextPC .x17 _ (by decide)).trans known128_17
    have read17 : (rX_bits (r 17)).run staged128 = .ok (variance0) staged128 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged128 .x17 _ src17]
    change (execute_ITYPE 3 (r 17) (r 17) .ANDI).run staged128 = _
    simp only [execute_ITYPE, run_bind, run_pure, read17]
    rfl
  have next128 : effect128.regs.get? .nextPC = some (relativeAddress c.p.base 132) := by
    simp [effect128, staged128, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step128 : (retireFetched executeSite).run q128 = .ok true q132 :=
    retire_base executeSite 0x0038f893 (.ITYPE (3, r 17, r 17, .ANDI))
      (relativeAddress c.p.base 128) (relativeAddress c.p.base 132) pc128 fetch128
      (decode128 q128 (landingDisabled c fr128)) exe128 next128
  have trace128 : Fetched c.p.base q128 [(relativeAddress c.p.base 128, none, none)] q132 := by
    apply fetchedSite 128 _ pc128 _ step128
    simp only [observeAt, pc128, bind, Option.bind, relativeDelta]
    rfl
  have known132_1 : q132.regs.get? .x1 = some (c.p.target) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x17 .x1 _ (by decide)] using known128_1
  have known132_11 : q132.regs.get? .x11 = some (adjusted) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x17 .x11 _ (by decide)] using known128_11
  have known132_14 : q132.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x17 .x14 _ (by decide)] using known128_14
  have known132_15 : q132.regs.get? .x15 = some (old) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x17 .x15 _ (by decide)] using known128_15
  have known132_16 : q132.regs.get? .x16 = some (delta) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x17 .x16 _ (by decide)] using known128_16
  have known132_5 : q132.regs.get? .x5 = some (varC) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x17 .x5 _ (by decide)] using known128_5
  have known132_6 : q132.regs.get? .x6 = some (delta >>> (2 : Nat)) := by
    simpa only [q132, effect128, staged128, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x17 .x6 _ (by decide)] using known128_6
  have known132_17 : q132.regs.get? .x17 = some (vLo) := by
    simp only [q132, effect128, read_put_other _ .PC .x17 _ (by decide), read_put]

  let staged132 := put q132 .nextPC (relativeAddress c.p.base 132 + 4#64)
  let effect132 := put staged132 .x16 (dLo)

  let q136 := put effect132 .PC (relativeAddress c.p.base 136)
  have sf132 := frameSet c fr132 .nextPC (relativeAddress c.p.base 132 + 4#64) (by simp [ScratchRegister])
  have ef132 := frameSet c sf132 .x16 (dLo) (by simp [ScratchRegister])
  have fr136 := frameSet c ef132 .PC (relativeAddress c.p.base 136) (by simp [ScratchRegister])
  have pc136 : q136.regs.get? .PC = some (relativeAddress c.p.base 136) := read_put _ .PC _
  have fetch132 : (fetch ()).run q132 = .ok (.F_Base 0x00387813) q132 := by
    rw [fetchAt c 132 (by decide) fr132 pc132]
    simp only [highHalf, show 132 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe132 : (executeSite (.ITYPE (3, r 16, r 16, .ANDI))).run staged132 = .ok (.Retire_Success ()) effect132 := by
    have src16 : staged132.regs.get? .x16 = some (delta) :=
      (read_put_other _ .nextPC .x16 _ (by decide)).trans known132_16
    have read16 : (rX_bits (r 16)).run staged132 = .ok (delta) staged132 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged132 .x16 _ src16]
    change (execute_ITYPE 3 (r 16) (r 16) .ANDI).run staged132 = _
    simp only [execute_ITYPE, run_bind, run_pure, read16]
    rfl
  have next132 : effect132.regs.get? .nextPC = some (relativeAddress c.p.base 136) := by
    simp [effect132, staged132, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step132 : (retireFetched executeSite).run q132 = .ok true q136 :=
    retire_base executeSite 0x00387813 (.ITYPE (3, r 16, r 16, .ANDI))
      (relativeAddress c.p.base 132) (relativeAddress c.p.base 136) pc132 fetch132
      (decode132 q132 (landingDisabled c fr132)) exe132 next132
  have trace132 : Fetched c.p.base q132 [(relativeAddress c.p.base 132, none, none)] q136 := by
    apply fetchedSite 132 _ pc132 _ step132
    simp only [observeAt, pc132, bind, Option.bind, relativeDelta]
    rfl
  have known136_1 : q136.regs.get? .x1 = some (c.p.target) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x16 .x1 _ (by decide)] using known132_1
  have known136_11 : q136.regs.get? .x11 = some (adjusted) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x16 .x11 _ (by decide)] using known132_11
  have known136_14 : q136.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x16 .x14 _ (by decide)] using known132_14
  have known136_15 : q136.regs.get? .x15 = some (old) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x16 .x15 _ (by decide)] using known132_15
  have known136_17 : q136.regs.get? .x17 = some (vLo) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x16 .x17 _ (by decide)] using known132_17
  have known136_5 : q136.regs.get? .x5 = some (varC) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x16 .x5 _ (by decide)] using known132_5
  have known136_6 : q136.regs.get? .x6 = some (delta >>> (2 : Nat)) := by
    simpa only [q136, effect132, staged132, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x16 .x6 _ (by decide)] using known132_6
  have known136_16 : q136.regs.get? .x16 = some (dLo) := by
    simp only [q136, effect132, read_put_other _ .PC .x16 _ (by decide), read_put]

  let staged136 := put q136 .nextPC (relativeAddress c.p.base 136 + 4#64)
  let effect136 := put staged136 .x6 (vBorrow)

  let q140 := put effect136 .PC (relativeAddress c.p.base 140)
  have sf136 := frameSet c fr136 .nextPC (relativeAddress c.p.base 136 + 4#64) (by simp [ScratchRegister])
  have ef136 := frameSet c sf136 .x6 (vBorrow) (by simp [ScratchRegister])
  have fr140 := frameSet c ef136 .PC (relativeAddress c.p.base 140) (by simp [ScratchRegister])
  have pc140 : q140.regs.get? .PC = some (relativeAddress c.p.base 140) := read_put _ .PC _
  have fetch136 : (fetch ()).run q136 = .ok (.F_Base 0x01183333) q136 := by
    rw [fetchAt c 136 (by decide) fr136 pc136]
    simp only [highHalf, show 136 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe136 : (executeSite (.RTYPE (r 17, r 16, r 6, .SLTU))).run staged136 = .ok (.Retire_Success ()) effect136 := by
    have src16 : staged136.regs.get? .x16 = some (dLo) :=
      (read_put_other _ .nextPC .x16 _ (by decide)).trans known136_16
    have read16 : (rX_bits (r 16)).run staged136 = .ok (dLo) staged136 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged136 .x16 _ src16]
    have src17 : staged136.regs.get? .x17 = some (vLo) :=
      (read_put_other _ .nextPC .x17 _ (by decide)).trans known136_17
    have read17 : (rX_bits (r 17)).run staged136 = .ok (vLo) staged136 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged136 .x17 _ src17]
    change (execute_RTYPE (r 17) (r 16) (r 6) .SLTU).run staged136 = _
    simp only [execute_RTYPE, run_bind, run_pure, read16, read17]
    have test : (zopz0zI_u dLo vLo) = decide (dLo.toNat < vLo.toNat) := by
      simp [zopz0zI_u, Sail.BitVec.toNatInt]
    simp only [test, effect136, vBorrow]
    by_cases h : dLo.toNat < vLo.toNat <;> simp only [h, decide_true, decide_false, if_true, if_false] <;> rfl
  have next136 : effect136.regs.get? .nextPC = some (relativeAddress c.p.base 140) := by
    simp [effect136, staged136, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step136 : (retireFetched executeSite).run q136 = .ok true q140 :=
    retire_base executeSite 0x01183333 (.RTYPE (r 17, r 16, r 6, .SLTU))
      (relativeAddress c.p.base 136) (relativeAddress c.p.base 140) pc136 fetch136
      (decode136 q136 (landingDisabled c fr136)) exe136 next136
  have trace136 : Fetched c.p.base q136 [(relativeAddress c.p.base 136, none, none)] q140 := by
    apply fetchedSite 136 _ pc136 _ step136
    simp only [observeAt, pc136, bind, Option.bind, relativeDelta]
    rfl
  have known140_1 : q140.regs.get? .x1 = some (c.p.target) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x6 .x1 _ (by decide)] using known136_1
  have known140_11 : q140.regs.get? .x11 = some (adjusted) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x6 .x11 _ (by decide)] using known136_11
  have known140_14 : q140.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x6 .x14 _ (by decide)] using known136_14
  have known140_15 : q140.regs.get? .x15 = some (old) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x6 .x15 _ (by decide)] using known136_15
  have known140_16 : q140.regs.get? .x16 = some (dLo) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x6 .x16 _ (by decide)] using known136_16
  have known140_17 : q140.regs.get? .x17 = some (vLo) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x6 .x17 _ (by decide)] using known136_17
  have known140_5 : q140.regs.get? .x5 = some (varC) := by
    simpa only [q140, effect136, staged136, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x6 .x5 _ (by decide)] using known136_5
  have known140_6 : q140.regs.get? .x6 = some (vBorrow) := by
    simp only [q140, effect136, read_put_other _ .PC .x6 _ (by decide), read_put]

  let staged140 := put q140 .nextPC (relativeAddress c.p.base 140 + 4#64)
  let effect140 := put staged140 .x5 (variance)

  let q144 := put effect140 .PC (relativeAddress c.p.base 144)
  have sf140 := frameSet c fr140 .nextPC (relativeAddress c.p.base 140 + 4#64) (by simp [ScratchRegister])
  have ef140 := frameSet c sf140 .x5 (variance) (by simp [ScratchRegister])
  have fr144 := frameSet c ef140 .PC (relativeAddress c.p.base 144) (by simp [ScratchRegister])
  have pc144 : q144.regs.get? .PC = some (relativeAddress c.p.base 144) := read_put _ .PC _
  have fetch140 : (fetch ()).run q140 = .ok (.F_Base 0x406282b3) q140 := by
    rw [fetchAt c 140 (by decide) fr140 pc140]
    simp only [highHalf, show 140 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe140 : (executeSite (.RTYPE (r 6, r 5, r 5, .SUB))).run staged140 = .ok (.Retire_Success ()) effect140 := by
    have src5 : staged140.regs.get? .x5 = some (varC) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known140_5
    have read5 : (rX_bits (r 5)).run staged140 = .ok (varC) staged140 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged140 .x5 _ src5]
    have src6 : staged140.regs.get? .x6 = some (vBorrow) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known140_6
    have read6 : (rX_bits (r 6)).run staged140 = .ok (vBorrow) staged140 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged140 .x6 _ src6]
    change (execute_RTYPE (r 6) (r 5) (r 5) .SUB).run staged140 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read6]
    rfl
  have next140 : effect140.regs.get? .nextPC = some (relativeAddress c.p.base 144) := by
    simp [effect140, staged140, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step140 : (retireFetched executeSite).run q140 = .ok true q144 :=
    retire_base executeSite 0x406282b3 (.RTYPE (r 6, r 5, r 5, .SUB))
      (relativeAddress c.p.base 140) (relativeAddress c.p.base 144) pc140 fetch140
      (decode140 q140 (landingDisabled c fr140)) exe140 next140
  have trace140 : Fetched c.p.base q140 [(relativeAddress c.p.base 140, none, none)] q144 := by
    apply fetchedSite 140 _ pc140 _ step140
    simp only [observeAt, pc140, bind, Option.bind, relativeDelta]
    rfl
  have known144_1 : q144.regs.get? .x1 = some (c.p.target) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known140_1
  have known144_11 : q144.regs.get? .x11 = some (adjusted) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known140_11
  have known144_14 : q144.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known140_14
  have known144_15 : q144.regs.get? .x15 = some (old) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known140_15
  have known144_16 : q144.regs.get? .x16 = some (dLo) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known140_16
  have known144_17 : q144.regs.get? .x17 = some (vLo) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known140_17
  have known144_6 : q144.regs.get? .x6 = some (vBorrow) := by
    simpa only [q144, effect140, staged140, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known140_6
  have known144_5 : q144.regs.get? .x5 = some (variance) := by
    simp only [q144, effect140, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged144 := put q144 .nextPC (relativeAddress c.p.base 144 + 4#64)
  let effect144 := patchWord staged144 (c.physical varianceOffset) (variance)

  let q148 := put effect144 .PC (relativeAddress c.p.base 148)
  have sf144 := frameSet c fr144 .nextPC (relativeAddress c.p.base 144 + 4#64) (by simp [ScratchRegister])
  have ef144 := frameStore c sf144 varianceOffset (variance) (by simp [varianceOffset])
  have fr148 := frameSet c ef144 .PC (relativeAddress c.p.base 148) (by simp [ScratchRegister])
  have pc148 : q148.regs.get? .PC = some (relativeAddress c.p.base 148) := read_put _ .PC _
  have fetch144 : (fetch ()).run q144 = .ok (.F_Base 0x00573c23) q144 := by
    rw [fetchAt c 144 (by decide) fr144 pc144]
    simp only [highHalf, show 144 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe144 : (executeSite (.STORE (24, r 5, r 14, 8))).run staged144 = .ok (.Retire_Success ()) effect144 := by
    have src5 : staged144.regs.get? .x5 = some (variance) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known144_5
    have read5 : (rX_bits (r 5)).run staged144 = .ok (variance) staged144 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged144 .x5 _ src5]
    have src14 : staged144.regs.get? .x14 = some (c.p.conn + latestOffset) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans known144_14
    have read14 : (rX_bits (r 14)).run staged144 = .ok (c.p.conn + latestOffset) staged144 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged144 .x14 _ src14]
    change (execute_STORE 24 (r 5) (r 14) 8).run staged144 = _
    exact writeMapped c 5 24 varianceOffset (variance) (by simp [varianceOffset])
      (by simp [latestOffset, varianceOffset, BitVec.add_assoc] <;> rfl)
      (alignedOffset _ 2280 c.stateExtent.1 (by decide)) sf144 src14 read5
  have next144 : effect144.regs.get? .nextPC = some (relativeAddress c.p.base 148) := by
    simp [effect144, staged144, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step144 : (retireFetched executeSite).run q144 = .ok true q148 :=
    retire_base executeSite 0x00573c23 (.STORE (24, r 5, r 14, 8))
      (relativeAddress c.p.base 144) (relativeAddress c.p.base 148) pc144 fetch144
      (decode144 q144 (landingDisabled c fr144)) exe144 next144
  have trace144 : Fetched c.p.base q144 [(relativeAddress c.p.base 144, none, some (c.p.conn + varianceOffset, 8))] q148 := by
    apply fetchedSite 144 _ pc144 _ step144
    simp only [observeAt, pc144, bind, Option.bind, relativeDelta]
    simp [known144_14, latestOffset, varianceOffset, BitVec.add_assoc]
  have known148_1 : q148.regs.get? .x1 = some (c.p.target) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide)] using known144_1
  have known148_11 : q148.regs.get? .x11 = some (adjusted) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide)] using known144_11
  have known148_14 : q148.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide)] using known144_14
  have known148_15 : q148.regs.get? .x15 = some (old) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide)] using known144_15
  have known148_16 : q148.regs.get? .x16 = some (dLo) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide)] using known144_16
  have known148_17 : q148.regs.get? .x17 = some (vLo) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide)] using known144_17
  have known148_5 : q148.regs.get? .x5 = some (variance) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide)] using known144_5
  have known148_6 : q148.regs.get? .x6 = some (vBorrow) := by
    simpa only [q148, effect144, staged144, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide)] using known144_6

  let staged148 := put q148 .nextPC (relativeAddress c.p.base 148 + 4#64)
  let effect148 := put staged148 .x5 (smoothA)

  let q152 := put effect148 .PC (relativeAddress c.p.base 152)
  have sf148 := frameSet c fr148 .nextPC (relativeAddress c.p.base 148 + 4#64) (by simp [ScratchRegister])
  have ef148 := frameSet c sf148 .x5 (smoothA) (by simp [ScratchRegister])
  have fr152 := frameSet c ef148 .PC (relativeAddress c.p.base 152) (by simp [ScratchRegister])
  have pc152 : q152.regs.get? .PC = some (relativeAddress c.p.base 152) := read_put _ .PC _
  have fetch148 : (fetch ()).run q148 = .ok (.F_Base 0x0037d293) q148 := by
    rw [fetchAt c 148 (by decide) fr148 pc148]
    simp only [highHalf, show 148 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe148 : (executeSite (.SHIFTIOP (3, r 15, r 5, .SRLI))).run staged148 = .ok (.Retire_Success ()) effect148 := by
    have src15 : staged148.regs.get? .x15 = some (old) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known148_15
    have read15 : (rX_bits (r 15)).run staged148 = .ok (old) staged148 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged148 .x15 _ src15]
    change (execute_SHIFTIOP 3 (r 15) (r 5) .SRLI).run staged148 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read15]
    rfl
  have next148 : effect148.regs.get? .nextPC = some (relativeAddress c.p.base 152) := by
    simp [effect148, staged148, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step148 : (retireFetched executeSite).run q148 = .ok true q152 :=
    retire_base executeSite 0x0037d293 (.SHIFTIOP (3, r 15, r 5, .SRLI))
      (relativeAddress c.p.base 148) (relativeAddress c.p.base 152) pc148 fetch148
      (decode148 q148 (landingDisabled c fr148)) exe148 next148
  have trace148 : Fetched c.p.base q148 [(relativeAddress c.p.base 148, none, none)] q152 := by
    apply fetchedSite 148 _ pc148 _ step148
    simp only [observeAt, pc148, bind, Option.bind, relativeDelta]
    rfl
  have known152_1 : q152.regs.get? .x1 = some (c.p.target) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known148_1
  have known152_11 : q152.regs.get? .x11 = some (adjusted) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known148_11
  have known152_14 : q152.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known148_14
  have known152_15 : q152.regs.get? .x15 = some (old) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known148_15
  have known152_16 : q152.regs.get? .x16 = some (dLo) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known148_16
  have known152_17 : q152.regs.get? .x17 = some (vLo) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known148_17
  have known152_6 : q152.regs.get? .x6 = some (vBorrow) := by
    simpa only [q152, effect148, staged148, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known148_6
  have known152_5 : q152.regs.get? .x5 = some (smoothA) := by
    simp only [q152, effect148, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged152 := put q152 .nextPC (relativeAddress c.p.base 152 + 4#64)
  let effect152 := put staged152 .x5 (smoothB)

  let q156 := put effect152 .PC (relativeAddress c.p.base 156)
  have sf152 := frameSet c fr152 .nextPC (relativeAddress c.p.base 152 + 4#64) (by simp [ScratchRegister])
  have ef152 := frameSet c sf152 .x5 (smoothB) (by simp [ScratchRegister])
  have fr156 := frameSet c ef152 .PC (relativeAddress c.p.base 156) (by simp [ScratchRegister])
  have pc156 : q156.regs.get? .PC = some (relativeAddress c.p.base 156) := read_put _ .PC _
  have fetch152 : (fetch ()).run q152 = .ok (.F_Base 0x405782b3) q152 := by
    rw [fetchAt c 152 (by decide) fr152 pc152]
    simp only [highHalf, show 152 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe152 : (executeSite (.RTYPE (r 5, r 15, r 5, .SUB))).run staged152 = .ok (.Retire_Success ()) effect152 := by
    have src5 : staged152.regs.get? .x5 = some (smoothA) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known152_5
    have read5 : (rX_bits (r 5)).run staged152 = .ok (smoothA) staged152 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged152 .x5 _ src5]
    have src15 : staged152.regs.get? .x15 = some (old) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known152_15
    have read15 : (rX_bits (r 15)).run staged152 = .ok (old) staged152 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged152 .x15 _ src15]
    change (execute_RTYPE (r 5) (r 15) (r 5) .SUB).run staged152 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read15]
    rfl
  have next152 : effect152.regs.get? .nextPC = some (relativeAddress c.p.base 156) := by
    simp [effect152, staged152, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step152 : (retireFetched executeSite).run q152 = .ok true q156 :=
    retire_base executeSite 0x405782b3 (.RTYPE (r 5, r 15, r 5, .SUB))
      (relativeAddress c.p.base 152) (relativeAddress c.p.base 156) pc152 fetch152
      (decode152 q152 (landingDisabled c fr152)) exe152 next152
  have trace152 : Fetched c.p.base q152 [(relativeAddress c.p.base 152, none, none)] q156 := by
    apply fetchedSite 152 _ pc152 _ step152
    simp only [observeAt, pc152, bind, Option.bind, relativeDelta]
    rfl
  have known156_1 : q156.regs.get? .x1 = some (c.p.target) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known152_1
  have known156_11 : q156.regs.get? .x11 = some (adjusted) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known152_11
  have known156_14 : q156.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known152_14
  have known156_15 : q156.regs.get? .x15 = some (old) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known152_15
  have known156_16 : q156.regs.get? .x16 = some (dLo) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known152_16
  have known156_17 : q156.regs.get? .x17 = some (vLo) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known152_17
  have known156_6 : q156.regs.get? .x6 = some (vBorrow) := by
    simpa only [q156, effect152, staged152, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known152_6
  have known156_5 : q156.regs.get? .x5 = some (smoothB) := by
    simp only [q156, effect152, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged156 := put q156 .nextPC (relativeAddress c.p.base 156 + 4#64)
  let effect156 := put staged156 .x6 (adjusted >>> (3 : Nat))

  let q160 := put effect156 .PC (relativeAddress c.p.base 160)
  have sf156 := frameSet c fr156 .nextPC (relativeAddress c.p.base 156 + 4#64) (by simp [ScratchRegister])
  have ef156 := frameSet c sf156 .x6 (adjusted >>> (3 : Nat)) (by simp [ScratchRegister])
  have fr160 := frameSet c ef156 .PC (relativeAddress c.p.base 160) (by simp [ScratchRegister])
  have pc160 : q160.regs.get? .PC = some (relativeAddress c.p.base 160) := read_put _ .PC _
  have fetch156 : (fetch ()).run q156 = .ok (.F_Base 0x0035d313) q156 := by
    rw [fetchAt c 156 (by decide) fr156 pc156]
    simp only [highHalf, show 156 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe156 : (executeSite (.SHIFTIOP (3, r 11, r 6, .SRLI))).run staged156 = .ok (.Retire_Success ()) effect156 := by
    have src11 : staged156.regs.get? .x11 = some (adjusted) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans known156_11
    have read11 : (rX_bits (r 11)).run staged156 = .ok (adjusted) staged156 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged156 .x11 _ src11]
    change (execute_SHIFTIOP 3 (r 11) (r 6) .SRLI).run staged156 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read11]
    rfl
  have next156 : effect156.regs.get? .nextPC = some (relativeAddress c.p.base 160) := by
    simp [effect156, staged156, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step156 : (retireFetched executeSite).run q156 = .ok true q160 :=
    retire_base executeSite 0x0035d313 (.SHIFTIOP (3, r 11, r 6, .SRLI))
      (relativeAddress c.p.base 156) (relativeAddress c.p.base 160) pc156 fetch156
      (decode156 q156 (landingDisabled c fr156)) exe156 next156
  have trace156 : Fetched c.p.base q156 [(relativeAddress c.p.base 156, none, none)] q160 := by
    apply fetchedSite 156 _ pc156 _ step156
    simp only [observeAt, pc156, bind, Option.bind, relativeDelta]
    rfl
  have known160_1 : q160.regs.get? .x1 = some (c.p.target) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x6 .x1 _ (by decide)] using known156_1
  have known160_11 : q160.regs.get? .x11 = some (adjusted) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x6 .x11 _ (by decide)] using known156_11
  have known160_14 : q160.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x6 .x14 _ (by decide)] using known156_14
  have known160_15 : q160.regs.get? .x15 = some (old) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x6 .x15 _ (by decide)] using known156_15
  have known160_16 : q160.regs.get? .x16 = some (dLo) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x6 .x16 _ (by decide)] using known156_16
  have known160_17 : q160.regs.get? .x17 = some (vLo) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x6 .x17 _ (by decide)] using known156_17
  have known160_5 : q160.regs.get? .x5 = some (smoothB) := by
    simpa only [q160, effect156, staged156, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x6 .x5 _ (by decide)] using known156_5
  have known160_6 : q160.regs.get? .x6 = some (adjusted >>> (3 : Nat)) := by
    simp only [q160, effect156, read_put_other _ .PC .x6 _ (by decide), read_put]

  let staged160 := put q160 .nextPC (relativeAddress c.p.base 160 + 2#64)
  let effect160 := put staged160 .x5 (smoothC)

  let q162 := put effect160 .PC (relativeAddress c.p.base 162)
  have sf160 := frameSet c fr160 .nextPC (relativeAddress c.p.base 160 + 2#64) (by simp [ScratchRegister])
  have ef160 := frameSet c sf160 .x5 (smoothC) (by simp [ScratchRegister])
  have fr162 := frameSet c ef160 .PC (relativeAddress c.p.base 162) (by simp [ScratchRegister])
  have pc162 : q162.regs.get? .PC = some (relativeAddress c.p.base 162) := read_put _ .PC _
  have fetch160 : (fetch ()).run q160 = .ok (.F_RVC 0x929a) q160 := by
    rw [fetchAt c 160 (by decide) fr160 pc160]
    rfl
  have exe160 : (executeSite (.C_ADD (r 5, r 6))).run staged160 = .ok (.Retire_Success ()) effect160 := by
    have src5 : staged160.regs.get? .x5 = some (smoothB) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known160_5
    have read5 : (rX_bits (r 5)).run staged160 = .ok (smoothB) staged160 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged160 .x5 _ src5]
    have src6 : staged160.regs.get? .x6 = some (adjusted >>> (3 : Nat)) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known160_6
    have read6 : (rX_bits (r 6)).run staged160 = .ok (adjusted >>> (3 : Nat)) staged160 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged160 .x6 _ src6]
    change (execute_RTYPE (r 6) (r 5) (r 5) .ADD).run staged160 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read6]
    rfl
  have next160 : effect160.regs.get? .nextPC = some (relativeAddress c.p.base 162) := by
    simp [effect160, staged160, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step160 : (retireFetched executeSite).run q160 = .ok true q162 :=
    retire_compressed executeSite 0x929a (.C_ADD (r 5, r 6))
      (relativeAddress c.p.base 160) (relativeAddress c.p.base 162) pc160 fetch160
      (decode160 q160 (zca_of_frame fr160 c.misa)) exe160 next160
  have trace160 : Fetched c.p.base q160 [(relativeAddress c.p.base 160, none, none)] q162 := by
    apply fetchedSite 160 _ pc160 _ step160
    simp only [observeAt, pc160, bind, Option.bind, relativeDelta]
    rfl
  have known162_1 : q162.regs.get? .x1 = some (c.p.target) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known160_1
  have known162_11 : q162.regs.get? .x11 = some (adjusted) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known160_11
  have known162_14 : q162.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known160_14
  have known162_15 : q162.regs.get? .x15 = some (old) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known160_15
  have known162_16 : q162.regs.get? .x16 = some (dLo) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known160_16
  have known162_17 : q162.regs.get? .x17 = some (vLo) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known160_17
  have known162_6 : q162.regs.get? .x6 = some (adjusted >>> (3 : Nat)) := by
    simpa only [q162, effect160, staged160, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known160_6
  have known162_5 : q162.regs.get? .x5 = some (smoothC) := by
    simp only [q162, effect160, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged162 := put q162 .nextPC (relativeAddress c.p.base 162 + 2#64)
  let effect162 := put staged162 .x15 (sLo)

  let q164 := put effect162 .PC (relativeAddress c.p.base 164)
  have sf162 := frameSet c fr162 .nextPC (relativeAddress c.p.base 162 + 2#64) (by simp [ScratchRegister])
  have ef162 := frameSet c sf162 .x15 (sLo) (by simp [ScratchRegister])
  have fr164 := frameSet c ef162 .PC (relativeAddress c.p.base 164) (by simp [ScratchRegister])
  have pc164 : q164.regs.get? .PC = some (relativeAddress c.p.base 164) := read_put _ .PC _
  have fetch162 : (fetch ()).run q162 = .ok (.F_RVC 0x8b9d) q162 := by
    rw [fetchAt c 162 (by decide) fr162 pc162]
    rfl
  have exe162 : (executeSite (.C_ANDI (7, cr 7))).run staged162 = .ok (.Retire_Success ()) effect162 := by
    have src15 : staged162.regs.get? .x15 = some (old) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known162_15
    have read15 : (rX_bits (r 15)).run staged162 = .ok (old) staged162 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged162 .x15 _ src15]
    change (execute_ITYPE 7 (r 15) (r 15) .ANDI).run staged162 = _
    simp only [execute_ITYPE, run_bind, run_pure, read15]
    rfl
  have next162 : effect162.regs.get? .nextPC = some (relativeAddress c.p.base 164) := by
    simp [effect162, staged162, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step162 : (retireFetched executeSite).run q162 = .ok true q164 :=
    retire_compressed executeSite 0x8b9d (.C_ANDI (7, cr 7))
      (relativeAddress c.p.base 162) (relativeAddress c.p.base 164) pc162 fetch162
      (decode162 q162 (zca_of_frame fr162 c.misa)) exe162 next162
  have trace162 : Fetched c.p.base q162 [(relativeAddress c.p.base 162, none, none)] q164 := by
    apply fetchedSite 162 _ pc162 _ step162
    simp only [observeAt, pc162, bind, Option.bind, relativeDelta]
    rfl
  have known164_1 : q164.regs.get? .x1 = some (c.p.target) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x15 .x1 _ (by decide)] using known162_1
  have known164_11 : q164.regs.get? .x11 = some (adjusted) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x15 .x11 _ (by decide)] using known162_11
  have known164_14 : q164.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x15 .x14 _ (by decide)] using known162_14
  have known164_16 : q164.regs.get? .x16 = some (dLo) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x15 .x16 _ (by decide)] using known162_16
  have known164_17 : q164.regs.get? .x17 = some (vLo) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x15 .x17 _ (by decide)] using known162_17
  have known164_5 : q164.regs.get? .x5 = some (smoothC) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x15 .x5 _ (by decide)] using known162_5
  have known164_6 : q164.regs.get? .x6 = some (adjusted >>> (3 : Nat)) := by
    simpa only [q164, effect162, staged162, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x15 .x6 _ (by decide)] using known162_6
  have known164_15 : q164.regs.get? .x15 = some (sLo) := by
    simp only [q164, effect162, read_put_other _ .PC .x15 _ (by decide), read_put]

  let staged164 := put q164 .nextPC (relativeAddress c.p.base 164 + 2#64)
  let effect164 := put staged164 .x11 (aLo)

  let q166 := put effect164 .PC (relativeAddress c.p.base 166)
  have sf164 := frameSet c fr164 .nextPC (relativeAddress c.p.base 164 + 2#64) (by simp [ScratchRegister])
  have ef164 := frameSet c sf164 .x11 (aLo) (by simp [ScratchRegister])
  have fr166 := frameSet c ef164 .PC (relativeAddress c.p.base 166) (by simp [ScratchRegister])
  have pc166 : q166.regs.get? .PC = some (relativeAddress c.p.base 166) := read_put _ .PC _
  have fetch164 : (fetch ()).run q164 = .ok (.F_RVC 0x899d) q164 := by
    rw [fetchAt c 164 (by decide) fr164 pc164]
    rfl
  have exe164 : (executeSite (.C_ANDI (7, cr 3))).run staged164 = .ok (.Retire_Success ()) effect164 := by
    have src11 : staged164.regs.get? .x11 = some (adjusted) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans known164_11
    have read11 : (rX_bits (r 11)).run staged164 = .ok (adjusted) staged164 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged164 .x11 _ src11]
    change (execute_ITYPE 7 (r 11) (r 11) .ANDI).run staged164 = _
    simp only [execute_ITYPE, run_bind, run_pure, read11]
    rfl
  have next164 : effect164.regs.get? .nextPC = some (relativeAddress c.p.base 166) := by
    simp [effect164, staged164, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step164 : (retireFetched executeSite).run q164 = .ok true q166 :=
    retire_compressed executeSite 0x899d (.C_ANDI (7, cr 3))
      (relativeAddress c.p.base 164) (relativeAddress c.p.base 166) pc164 fetch164
      (decode164 q164 (zca_of_frame fr164 c.misa)) exe164 next164
  have trace164 : Fetched c.p.base q164 [(relativeAddress c.p.base 164, none, none)] q166 := by
    apply fetchedSite 164 _ pc164 _ step164
    simp only [observeAt, pc164, bind, Option.bind, relativeDelta]
    rfl
  have known166_1 : q166.regs.get? .x1 = some (c.p.target) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x11 .x1 _ (by decide)] using known164_1
  have known166_14 : q166.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x11 .x14 _ (by decide)] using known164_14
  have known166_15 : q166.regs.get? .x15 = some (sLo) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x11 .x15 _ (by decide)] using known164_15
  have known166_16 : q166.regs.get? .x16 = some (dLo) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x11 .x16 _ (by decide)] using known164_16
  have known166_17 : q166.regs.get? .x17 = some (vLo) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x11 .x17 _ (by decide)] using known164_17
  have known166_5 : q166.regs.get? .x5 = some (smoothC) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x11 .x5 _ (by decide)] using known164_5
  have known166_6 : q166.regs.get? .x6 = some (adjusted >>> (3 : Nat)) := by
    simpa only [q166, effect164, staged164, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x11 .x6 _ (by decide)] using known164_6
  have known166_11 : q166.regs.get? .x11 = some (aLo) := by
    simp only [q166, effect164, read_put_other _ .PC .x11 _ (by decide), read_put]

  let staged166 := put q166 .nextPC (relativeAddress c.p.base 166 + 4#64)
  let effect166 := put staged166 .x6 (sBorrow)

  let q170 := put effect166 .PC (relativeAddress c.p.base 170)
  have sf166 := frameSet c fr166 .nextPC (relativeAddress c.p.base 166 + 4#64) (by simp [ScratchRegister])
  have ef166 := frameSet c sf166 .x6 (sBorrow) (by simp [ScratchRegister])
  have fr170 := frameSet c ef166 .PC (relativeAddress c.p.base 170) (by simp [ScratchRegister])
  have pc170 : q170.regs.get? .PC = some (relativeAddress c.p.base 170) := read_put _ .PC _
  have fetch166 : (fetch ()).run q166 = .ok (.F_Base 0x00f5b333) q166 := by
    rw [fetchAt c 166 (by decide) fr166 pc166]
    simp only [highHalf, show 166 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe166 : (executeSite (.RTYPE (r 15, r 11, r 6, .SLTU))).run staged166 = .ok (.Retire_Success ()) effect166 := by
    have src11 : staged166.regs.get? .x11 = some (aLo) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans known166_11
    have read11 : (rX_bits (r 11)).run staged166 = .ok (aLo) staged166 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged166 .x11 _ src11]
    have src15 : staged166.regs.get? .x15 = some (sLo) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known166_15
    have read15 : (rX_bits (r 15)).run staged166 = .ok (sLo) staged166 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged166 .x15 _ src15]
    change (execute_RTYPE (r 15) (r 11) (r 6) .SLTU).run staged166 = _
    simp only [execute_RTYPE, run_bind, run_pure, read11, read15]
    have test : (zopz0zI_u aLo sLo) = decide (aLo.toNat < sLo.toNat) := by
      simp [zopz0zI_u, Sail.BitVec.toNatInt]
    simp only [test, effect166, sBorrow]
    by_cases h : aLo.toNat < sLo.toNat <;> simp only [h, decide_true, decide_false, if_true, if_false] <;> rfl
  have next166 : effect166.regs.get? .nextPC = some (relativeAddress c.p.base 170) := by
    simp [effect166, staged166, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step166 : (retireFetched executeSite).run q166 = .ok true q170 :=
    retire_base executeSite 0x00f5b333 (.RTYPE (r 15, r 11, r 6, .SLTU))
      (relativeAddress c.p.base 166) (relativeAddress c.p.base 170) pc166 fetch166
      (decode166 q166 (landingDisabled c fr166)) exe166 next166
  have trace166 : Fetched c.p.base q166 [(relativeAddress c.p.base 166, none, none)] q170 := by
    apply fetchedSite 166 _ pc166 _ step166
    simp only [observeAt, pc166, bind, Option.bind, relativeDelta]
    rfl
  have known170_1 : q170.regs.get? .x1 = some (c.p.target) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x6 .x1 _ (by decide)] using known166_1
  have known170_11 : q170.regs.get? .x11 = some (aLo) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x6 .x11 _ (by decide)] using known166_11
  have known170_14 : q170.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x6 .x14 _ (by decide)] using known166_14
  have known170_15 : q170.regs.get? .x15 = some (sLo) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x6 .x15 _ (by decide)] using known166_15
  have known170_16 : q170.regs.get? .x16 = some (dLo) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x6 .x16 _ (by decide)] using known166_16
  have known170_17 : q170.regs.get? .x17 = some (vLo) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x6 .x17 _ (by decide)] using known166_17
  have known170_5 : q170.regs.get? .x5 = some (smoothC) := by
    simpa only [q170, effect166, staged166, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x6 .x5 _ (by decide)] using known166_5
  have known170_6 : q170.regs.get? .x6 = some (sBorrow) := by
    simp only [q170, effect166, read_put_other _ .PC .x6 _ (by decide), read_put]

  let staged170 := put q170 .nextPC (relativeAddress c.p.base 170 + 4#64)
  let effect170 := put staged170 .x5 (smooth)

  let q174 := put effect170 .PC (relativeAddress c.p.base 174)
  have sf170 := frameSet c fr170 .nextPC (relativeAddress c.p.base 170 + 4#64) (by simp [ScratchRegister])
  have ef170 := frameSet c sf170 .x5 (smooth) (by simp [ScratchRegister])
  have fr174 := frameSet c ef170 .PC (relativeAddress c.p.base 174) (by simp [ScratchRegister])
  have pc174 : q174.regs.get? .PC = some (relativeAddress c.p.base 174) := read_put _ .PC _
  have fetch170 : (fetch ()).run q170 = .ok (.F_Base 0x406282b3) q170 := by
    rw [fetchAt c 170 (by decide) fr170 pc170]
    simp only [highHalf, show 170 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe170 : (executeSite (.RTYPE (r 6, r 5, r 5, .SUB))).run staged170 = .ok (.Retire_Success ()) effect170 := by
    have src5 : staged170.regs.get? .x5 = some (smoothC) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known170_5
    have read5 : (rX_bits (r 5)).run staged170 = .ok (smoothC) staged170 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged170 .x5 _ src5]
    have src6 : staged170.regs.get? .x6 = some (sBorrow) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known170_6
    have read6 : (rX_bits (r 6)).run staged170 = .ok (sBorrow) staged170 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged170 .x6 _ src6]
    change (execute_RTYPE (r 6) (r 5) (r 5) .SUB).run staged170 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read6]
    rfl
  have next170 : effect170.regs.get? .nextPC = some (relativeAddress c.p.base 174) := by
    simp [effect170, staged170, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step170 : (retireFetched executeSite).run q170 = .ok true q174 :=
    retire_base executeSite 0x406282b3 (.RTYPE (r 6, r 5, r 5, .SUB))
      (relativeAddress c.p.base 170) (relativeAddress c.p.base 174) pc170 fetch170
      (decode170 q170 (landingDisabled c fr170)) exe170 next170
  have trace170 : Fetched c.p.base q170 [(relativeAddress c.p.base 170, none, none)] q174 := by
    apply fetchedSite 170 _ pc170 _ step170
    simp only [observeAt, pc170, bind, Option.bind, relativeDelta]
    rfl
  have known174_1 : q174.regs.get? .x1 = some (c.p.target) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x5 .x1 _ (by decide)] using known170_1
  have known174_11 : q174.regs.get? .x11 = some (aLo) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x5 .x11 _ (by decide)] using known170_11
  have known174_14 : q174.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x5 .x14 _ (by decide)] using known170_14
  have known174_15 : q174.regs.get? .x15 = some (sLo) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x5 .x15 _ (by decide)] using known170_15
  have known174_16 : q174.regs.get? .x16 = some (dLo) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x5 .x16 _ (by decide)] using known170_16
  have known174_17 : q174.regs.get? .x17 = some (vLo) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x5 .x17 _ (by decide)] using known170_17
  have known174_6 : q174.regs.get? .x6 = some (sBorrow) := by
    simpa only [q174, effect170, staged170, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x5 .x6 _ (by decide)] using known170_6
  have known174_5 : q174.regs.get? .x5 = some (smooth) := by
    simp only [q174, effect170, read_put_other _ .PC .x5 _ (by decide), read_put]

  let staged174 := put q174 .nextPC (relativeAddress c.p.base 174 + 4#64)
  let effect174 := patchWord staged174 (c.physical smoothedOffset) (smooth)

  let q178 := put effect174 .PC (relativeAddress c.p.base 178)
  have sf174 := frameSet c fr174 .nextPC (relativeAddress c.p.base 174 + 4#64) (by simp [ScratchRegister])
  have ef174 := frameStore c sf174 smoothedOffset (smooth) (by simp [smoothedOffset])
  have fr178 := frameSet c ef174 .PC (relativeAddress c.p.base 178) (by simp [ScratchRegister])
  have pc178 : q178.regs.get? .PC = some (relativeAddress c.p.base 178) := read_put _ .PC _
  have fetch174 : (fetch ()).run q174 = .ok (.F_Base 0x00573823) q174 := by
    rw [fetchAt c 174 (by decide) fr174 pc174]
    simp only [highHalf, show 174 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe174 : (executeSite (.STORE (16, r 5, r 14, 8))).run staged174 = .ok (.Retire_Success ()) effect174 := by
    have src5 : staged174.regs.get? .x5 = some (smooth) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans known174_5
    have read5 : (rX_bits (r 5)).run staged174 = .ok (smooth) staged174 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged174 .x5 _ src5]
    have src14 : staged174.regs.get? .x14 = some (c.p.conn + latestOffset) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans known174_14
    have read14 : (rX_bits (r 14)).run staged174 = .ok (c.p.conn + latestOffset) staged174 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged174 .x14 _ src14]
    change (execute_STORE 16 (r 5) (r 14) 8).run staged174 = _
    exact writeMapped c 5 16 smoothedOffset (smooth) (by simp [smoothedOffset])
      (by simp [latestOffset, smoothedOffset, BitVec.add_assoc] <;> rfl)
      (alignedOffset _ 2272 c.stateExtent.1 (by decide)) sf174 src14 read5
  have next174 : effect174.regs.get? .nextPC = some (relativeAddress c.p.base 178) := by
    simp [effect174, staged174, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step174 : (retireFetched executeSite).run q174 = .ok true q178 :=
    retire_base executeSite 0x00573823 (.STORE (16, r 5, r 14, 8))
      (relativeAddress c.p.base 174) (relativeAddress c.p.base 178) pc174 fetch174
      (decode174 q174 (landingDisabled c fr174)) exe174 next174
  have trace174 : Fetched c.p.base q174 [(relativeAddress c.p.base 174, none, some (c.p.conn + smoothedOffset, 8))] q178 := by
    apply fetchedSite 174 _ pc174 _ step174
    simp only [observeAt, pc174, bind, Option.bind, relativeDelta]
    simp [known174_14, latestOffset, smoothedOffset, BitVec.add_assoc]
  have known178_1 : q178.regs.get? .x1 = some (c.p.target) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide)] using known174_1
  have known178_11 : q178.regs.get? .x11 = some (aLo) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide)] using known174_11
  have known178_14 : q178.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide)] using known174_14
  have known178_15 : q178.regs.get? .x15 = some (sLo) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide)] using known174_15
  have known178_16 : q178.regs.get? .x16 = some (dLo) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide)] using known174_16
  have known178_17 : q178.regs.get? .x17 = some (vLo) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide)] using known174_17
  have known178_5 : q178.regs.get? .x5 = some (smooth) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide)] using known174_5
  have known178_6 : q178.regs.get? .x6 = some (sBorrow) := by
    simpa only [q178, effect174, staged174, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide)] using known174_6

  let staged178 := put q178 .nextPC (relativeAddress c.p.base 178 + 2#64)
  let effect178 := put staged178 .x10 (0)

  let q180 := put effect178 .PC (relativeAddress c.p.base 180)
  have sf178 := frameSet c fr178 .nextPC (relativeAddress c.p.base 178 + 2#64) (by simp [ScratchRegister])
  have ef178 := frameSet c sf178 .x10 (0) (by simp [ScratchRegister])
  have fr180 := frameSet c ef178 .PC (relativeAddress c.p.base 180) (by simp [ScratchRegister])
  have pc180 : q180.regs.get? .PC = some (relativeAddress c.p.base 180) := read_put _ .PC _
  have fetch178 : (fetch ()).run q178 = .ok (.F_RVC 0x4501) q178 := by
    rw [fetchAt c 178 (by decide) fr178 pc178]
    rfl
  have exe178 : (executeSite (.C_LI (0, r 10))).run staged178 = .ok (.Retire_Success ()) effect178 := by
    have read0 : (rX_bits (r 0)).run staged178 = .ok 0 staged178 := rfl
    change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run staged178 = _
    simp only [execute_ITYPE, run_bind, run_pure, read0]
    rfl
  have next178 : effect178.regs.get? .nextPC = some (relativeAddress c.p.base 180) := by
    simp [effect178, staged178, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step178 : (retireFetched executeSite).run q178 = .ok true q180 :=
    retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
      (relativeAddress c.p.base 178) (relativeAddress c.p.base 180) pc178 fetch178
      (decode178 q178 (zca_of_frame fr178 c.misa)) exe178 next178
  have trace178 : Fetched c.p.base q178 [(relativeAddress c.p.base 178, none, none)] q180 := by
    apply fetchedSite 178 _ pc178 _ step178
    simp only [observeAt, pc178, bind, Option.bind, relativeDelta]
    rfl
  have known180_1 : q180.regs.get? .x1 = some (c.p.target) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x1 _ (by decide), read_put_other _ .nextPC .x1 _ (by decide), read_put_other _ .x10 .x1 _ (by decide)] using known178_1
  have known180_11 : q180.regs.get? .x11 = some (aLo) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x10 .x11 _ (by decide)] using known178_11
  have known180_14 : q180.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x10 .x14 _ (by decide)] using known178_14
  have known180_15 : q180.regs.get? .x15 = some (sLo) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x10 .x15 _ (by decide)] using known178_15
  have known180_16 : q180.regs.get? .x16 = some (dLo) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x16 _ (by decide), read_put_other _ .nextPC .x16 _ (by decide), read_put_other _ .x10 .x16 _ (by decide)] using known178_16
  have known180_17 : q180.regs.get? .x17 = some (vLo) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x17 _ (by decide), read_put_other _ .nextPC .x17 _ (by decide), read_put_other _ .x10 .x17 _ (by decide)] using known178_17
  have known180_5 : q180.regs.get? .x5 = some (smooth) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x10 .x5 _ (by decide)] using known178_5
  have known180_6 : q180.regs.get? .x6 = some (sBorrow) := by
    simpa only [q180, effect178, staged178, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x10 .x6 _ (by decide)] using known178_6
  have known180_10 : q180.regs.get? .x10 = some (0) := by
    simp only [q180, effect178, read_put_other _ .PC .x10 _ (by decide), read_put]

  let staged180 := put q180 .nextPC (relativeAddress c.p.base 180 + 2#64)
  let effect180 := put staged180 .nextPC (c.p.target)

  let q182 := put effect180 .PC (c.p.target)
  have sf180 := frameSet c fr180 .nextPC (relativeAddress c.p.base 180 + 2#64) (by simp [ScratchRegister])
  have ef180 := frameSet c sf180 .nextPC (c.p.target) (by simp [ScratchRegister])
  have fr182 := frameSet c ef180 .PC (c.p.target) (by simp [ScratchRegister])
  have pc182 : q182.regs.get? .PC = some (c.p.target) := read_put _ .PC _
  have fetch180 : (fetch ()).run q180 = .ok (.F_RVC 0x8082) q180 := by
    rw [fetchAt c 180 (by decide) fr180 pc180]
    rfl
  have exe180 : (executeSite (.C_JR (r 1))).run staged180 = .ok (.Retire_Success ()) effect180 := by
    have src1 : staged180.regs.get? .x1 = some (c.p.target) :=
      (read_put_other _ .nextPC .x1 _ (by decide)).trans known180_1
    apply run_link_return staged180 _ _ src1 (read_put _ .nextPC _)
      c.target (zca_of_frame sf180 c.misa) (landingDisabled c sf180)
  have next180 : effect180.regs.get? .nextPC = some (c.p.target) := by
    simp [effect180, staged180, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step180 : (retireFetched executeSite).run q180 = .ok true q182 :=
    retire_compressed executeSite 0x8082 (.C_JR (r 1))
      (relativeAddress c.p.base 180) (c.p.target) pc180 fetch180
      (decode180 q180 (zca_of_frame fr180 c.misa)) exe180 next180
  have trace180 : Fetched c.p.base q180 [(relativeAddress c.p.base 180, none, none)] q182 := by
    apply fetchedSite 180 _ pc180 _ step180
    simp only [observeAt, pc180, bind, Option.bind, relativeDelta]
    rfl

  have keptstaged110 : RetainsRegs s staged110 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 110 + 4#64)
  have kepteffect110 : RetainsRegs s effect110 := keptstaged110.set .x17 (variance0)
  have keptq114 : RetainsRegs s q114 := kepteffect110.set .PC (relativeAddress c.p.base 114)
  have keptstaged114 : RetainsRegs s staged114 := keptq114.set .nextPC (relativeAddress c.p.base 114 + 4#64)
  have kepteffect114 : RetainsRegs s effect114 := keptstaged114.set .x5 (varA)
  have keptq118 : RetainsRegs s q118 := kepteffect114.set .PC (relativeAddress c.p.base 118)
  have keptstaged118 : RetainsRegs s staged118 := keptq118.set .nextPC (relativeAddress c.p.base 118 + 4#64)
  have kepteffect118 : RetainsRegs s effect118 := keptstaged118.set .x5 (varB)
  have keptq122 : RetainsRegs s q122 := kepteffect118.set .PC (relativeAddress c.p.base 122)
  have keptstaged122 : RetainsRegs s staged122 := keptq122.set .nextPC (relativeAddress c.p.base 122 + 4#64)
  have kepteffect122 : RetainsRegs s effect122 := keptstaged122.set .x6 (delta >>> (2 : Nat))
  have keptq126 : RetainsRegs s q126 := kepteffect122.set .PC (relativeAddress c.p.base 126)
  have keptstaged126 : RetainsRegs s staged126 := keptq126.set .nextPC (relativeAddress c.p.base 126 + 2#64)
  have kepteffect126 : RetainsRegs s effect126 := keptstaged126.set .x5 (varC)
  have keptq128 : RetainsRegs s q128 := kepteffect126.set .PC (relativeAddress c.p.base 128)
  have keptstaged128 : RetainsRegs s staged128 := keptq128.set .nextPC (relativeAddress c.p.base 128 + 4#64)
  have kepteffect128 : RetainsRegs s effect128 := keptstaged128.set .x17 (vLo)
  have keptq132 : RetainsRegs s q132 := kepteffect128.set .PC (relativeAddress c.p.base 132)
  have keptstaged132 : RetainsRegs s staged132 := keptq132.set .nextPC (relativeAddress c.p.base 132 + 4#64)
  have kepteffect132 : RetainsRegs s effect132 := keptstaged132.set .x16 (dLo)
  have keptq136 : RetainsRegs s q136 := kepteffect132.set .PC (relativeAddress c.p.base 136)
  have keptstaged136 : RetainsRegs s staged136 := keptq136.set .nextPC (relativeAddress c.p.base 136 + 4#64)
  have kepteffect136 : RetainsRegs s effect136 := keptstaged136.set .x6 (vBorrow)
  have keptq140 : RetainsRegs s q140 := kepteffect136.set .PC (relativeAddress c.p.base 140)
  have keptstaged140 : RetainsRegs s staged140 := keptq140.set .nextPC (relativeAddress c.p.base 140 + 4#64)
  have kepteffect140 : RetainsRegs s effect140 := keptstaged140.set .x5 (variance)
  have keptq144 : RetainsRegs s q144 := kepteffect140.set .PC (relativeAddress c.p.base 144)
  have keptstaged144 : RetainsRegs s staged144 := keptq144.set .nextPC (relativeAddress c.p.base 144 + 4#64)
  have kepteffect144 : RetainsRegs s effect144 := keptstaged144.wordStore (c.physical varianceOffset) (variance)
  have keptq148 : RetainsRegs s q148 := kepteffect144.set .PC (relativeAddress c.p.base 148)
  have keptstaged148 : RetainsRegs s staged148 := keptq148.set .nextPC (relativeAddress c.p.base 148 + 4#64)
  have kepteffect148 : RetainsRegs s effect148 := keptstaged148.set .x5 (smoothA)
  have keptq152 : RetainsRegs s q152 := kepteffect148.set .PC (relativeAddress c.p.base 152)
  have keptstaged152 : RetainsRegs s staged152 := keptq152.set .nextPC (relativeAddress c.p.base 152 + 4#64)
  have kepteffect152 : RetainsRegs s effect152 := keptstaged152.set .x5 (smoothB)
  have keptq156 : RetainsRegs s q156 := kepteffect152.set .PC (relativeAddress c.p.base 156)
  have keptstaged156 : RetainsRegs s staged156 := keptq156.set .nextPC (relativeAddress c.p.base 156 + 4#64)
  have kepteffect156 : RetainsRegs s effect156 := keptstaged156.set .x6 (adjusted >>> (3 : Nat))
  have keptq160 : RetainsRegs s q160 := kepteffect156.set .PC (relativeAddress c.p.base 160)
  have keptstaged160 : RetainsRegs s staged160 := keptq160.set .nextPC (relativeAddress c.p.base 160 + 2#64)
  have kepteffect160 : RetainsRegs s effect160 := keptstaged160.set .x5 (smoothC)
  have keptq162 : RetainsRegs s q162 := kepteffect160.set .PC (relativeAddress c.p.base 162)
  have keptstaged162 : RetainsRegs s staged162 := keptq162.set .nextPC (relativeAddress c.p.base 162 + 2#64)
  have kepteffect162 : RetainsRegs s effect162 := keptstaged162.set .x15 (sLo)
  have keptq164 : RetainsRegs s q164 := kepteffect162.set .PC (relativeAddress c.p.base 164)
  have keptstaged164 : RetainsRegs s staged164 := keptq164.set .nextPC (relativeAddress c.p.base 164 + 2#64)
  have kepteffect164 : RetainsRegs s effect164 := keptstaged164.set .x11 (aLo)
  have keptq166 : RetainsRegs s q166 := kepteffect164.set .PC (relativeAddress c.p.base 166)
  have keptstaged166 : RetainsRegs s staged166 := keptq166.set .nextPC (relativeAddress c.p.base 166 + 4#64)
  have kepteffect166 : RetainsRegs s effect166 := keptstaged166.set .x6 (sBorrow)
  have keptq170 : RetainsRegs s q170 := kepteffect166.set .PC (relativeAddress c.p.base 170)
  have keptstaged170 : RetainsRegs s staged170 := keptq170.set .nextPC (relativeAddress c.p.base 170 + 4#64)
  have kepteffect170 : RetainsRegs s effect170 := keptstaged170.set .x5 (smooth)
  have keptq174 : RetainsRegs s q174 := kepteffect170.set .PC (relativeAddress c.p.base 174)
  have keptstaged174 : RetainsRegs s staged174 := keptq174.set .nextPC (relativeAddress c.p.base 174 + 4#64)
  have kepteffect174 : RetainsRegs s effect174 := keptstaged174.wordStore (c.physical smoothedOffset) (smooth)
  have keptq178 : RetainsRegs s q178 := kepteffect174.set .PC (relativeAddress c.p.base 178)
  have keptstaged178 : RetainsRegs s staged178 := keptq178.set .nextPC (relativeAddress c.p.base 178 + 2#64)
  have kepteffect178 : RetainsRegs s effect178 := keptstaged178.set .x10 (0)
  have keptq180 : RetainsRegs s q180 := kepteffect178.set .PC (relativeAddress c.p.base 180)
  have keptstaged180 : RetainsRegs s staged180 := keptq180.set .nextPC (relativeAddress c.p.base 180 + 2#64)
  have kepteffect180 : RetainsRegs s effect180 := keptstaged180.set .nextPC (c.p.target)
  have keptq182 : RetainsRegs s q182 := kepteffect180.set .PC (c.p.target)
  refine ⟨q182, keptq182, ?_, ?_, pc182, ?_, ?_⟩
  · simpa only [readEvent, pureEvent, writeEvent, List.append_assoc] using pushTrace trace110 (pushTrace trace114 (pushTrace trace118 (pushTrace trace122 (pushTrace trace126 (pushTrace trace128 (pushTrace trace132 (pushTrace trace136 (pushTrace trace140 (pushTrace trace144 (pushTrace trace148 (pushTrace trace152 (pushTrace trace156 (pushTrace trace160 (pushTrace trace162 (pushTrace trace164 (pushTrace trace166 (pushTrace trace170 (pushTrace trace174 (pushTrace trace178 (trace180))))))))))))))))))))
  · simp only [q182, effect180, staged180, q180, effect178, staged178, q178, effect174, staged174, q174, effect170, staged170, q170, effect166, staged166, q166, effect164, staged164, q164, effect162, staged162, q162, effect160, staged160, q160, effect156, staged156, q156, effect152, staged152, q152, effect148, staged148, q148, effect144, staged144, q144, effect140, staged140, q140, effect136, staged136, q136, effect132, staged132, q132, effect128, staged128, q128, effect126, staged126, q126, effect122, staged122, q122, effect118, staged118, q118, effect114, staged114, q114, effect110, staged110, q110, putMem]
    repeat apply patchMemCongr
    rfl
  · simp [q182, effect180, staged180, q180, effect178, staged178, q178, effect174, staged174, q174, effect170, staged170, q170, effect166, staged166, q166, effect164, staged164, q164, effect162, staged162, q162, effect160, staged160, q160, effect156, staged156, q156, effect152, staged152, q152, effect148, staged148, q148, effect144, staged144, q144, effect140, staged140, q140, effect136, staged136, q136, effect132, staged132, q132, effect128, staged128, q128, effect126, staged126, q126, effect122, staged122, q122, effect118, staged118, q118, effect114, staged114, q114, effect110, staged110, q110, put, Std.ExtDHashMap.get?_insert, patchRegs, status]
  · intro reg hp hn e5 e6 e10 e11 e15 e16 e17
    simp only [q182, effect180, staged180, q180, effect178, staged178, q178, effect174, staged174, q174, effect170, staged170, q170, effect166, staged166, q166, effect164, staged164, q164, effect162, staged162, q162, effect160, staged160, q160, effect156, staged156, q156, effect152, staged152, q152, effect148, staged148, q148, effect144, staged144, q144, effect140, staged140, q140, effect136, staged136, q136, effect132, staged132, q132, effect128, staged128, q128, effect126, staged126, q126, effect122, staged122, q122, effect118, staged118, q118, effect114, staged114, q114, effect110, staged110, q110, patchRegs,
      read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
      read_put_other _ .x5 reg _ e5, read_put_other _ .x6 reg _ e6, read_put_other _ .x10 reg _ e10,
      read_put_other _ .x11 reg _ e11, read_put_other _ .x15 reg _ e15, read_put_other _ .x16 reg _ e16,
      read_put_other _ .x17 reg _ e17]

private theorem beqZeroEffect (c : Context) {s : RAMMachine} (word : Word)
    (imm : BitVec 13) (rs : BitVec 5) (off target : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (src : (rX_bits (r rs)).run s = .ok word s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ offsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r 0) (r rs) .BEQ).run s = .ok (.Retire_Success ())
      (if word = 0 then put s .nextPC (relativeAddress c.p.base target) else s) := by
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  have jump := permit_jump s _ (c.codeAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, run_pure, src, zero, beq_iff_eq, run_read s .PC _ pc, dest, jump]
  by_cases h : word = 0#64 <;>
    simp [h, run_bind, run_pure, run_read s .PC _ pc, dest, jump, RETIRE_SUCCESS]

private theorem rvMask (v : Word) : v &&& 8#64 = 0#64 ↔ confirmed v = false := by
  change v &&& 8#64 = 0#64 ↔ v.getLsbD 3 = false
  have mask (i : Nat) (hi : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [show 8#64 = BitVec.ofNat 64 (2^3) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [hi]
  constructor
  · intro z
    have eq := congrArg (fun x : Word => x.getLsbD 3) z
    change (v &&& 8#64).getLsbD 3 = (0#64).getLsbD 3 at eq
    rw [BitVec.getLsbD_and, mask 3 (by decide), BitVec.getLsbD_zero] at eq
    simpa only [decide_true, Bool.and_true] using eq
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases e : 3 = i
    · subst i; simpa only [decide_true, Bool.and_true] using h
    · simp [e]

private theorem twoWay {c : Context} {s : RAMMachine} (off fresh taken : Nat) (choice : Prop) [Decidable choice]
    (bits : BitVec 32) (ins : instruction)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (fallthrough : relativeAddress c.p.base off + 4#64 = relativeAddress c.p.base fresh)
    (fetch : (fetch ()).run s = .ok (.F_Base bits) s)
    (decode : (encdec_backwards bits).run s = .ok ins s)
    (exe : let staged := put s .nextPC (relativeAddress c.p.base off + 4#64)
      (executeSite ins).run staged = .ok (.Retire_Success ())
        (if choice then put staged .nextPC (relativeAddress c.p.base taken) else staged))
    (obs : observeAt c.p.base s = some (pureEvent c off)) :
    let staged := put s .nextPC (relativeAddress c.p.base off + 4#64)
    let yes := put (put staged .nextPC (relativeAddress c.p.base taken)) .PC (relativeAddress c.p.base taken)
    let no := put staged .PC (relativeAddress c.p.base fresh)
    Fetched c.p.base s [pureEvent c off] (if choice then yes else no) := by
  dsimp only at exe ⊢
  by_cases h : choice
  · simp only [h, if_true] at exe ⊢
    apply Fetched.next obs ?_ (.done _)
    exact retire_base executeSite bits ins _ _ pc fetch decode exe (read_put _ .nextPC _)
  · simp only [h, if_false] at exe ⊢
    apply Fetched.next obs ?_ (.done _)
    exact retire_base executeSite bits ins _ _ pc fetch decode exe ((read_put _ .nextPC _).trans (congrArg some fallthrough))


private theorem repeatedCap (c : Context) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 58))
    (conn : s.regs.get? .x10 = some c.p.conn)
    (delayAddr : s.regs.get? .x12 = some c.p.delayPtr) :
    let conf := confirmedHandshake c
    let d := delay c
    let lim := cap c
    ∃ t, RetainsRegs s t ∧ Fetched c.p.base s ([readEvent c 58 c.p.delayPtr, readEvent c 60 (c.p.conn + flagsOffset),
        pureEvent c 64, pureEvent c 68] ++ (if conf then
          [pureEvent c 72, readEvent c 76 (c.p.conn + delayOffset), pureEvent c 80] ++
          (if d.toNat < lim.toNat then [] else [pureEvent c 84]) else [])) t ∧
      ProtectedFrame c.footprint c.p.entry t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 86) ∧
      t.regs.get? .x12 = some (cappedDelay conf d lim) ∧ t.mem = s.mem ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x6 → reg ≠ .x12 → reg ≠ .x13 →
        t.regs.get? reg = s.regs.get? reg := by
  let d := delay c
  let lim := cap c
  let flags := mappedBytes c.map (c.p.conn + flagsOffset) 8
  let conf := confirmedHandshake c
  let masked := flags &&& 8#64
  let q58 := s


  let staged58 := put q58 .nextPC (relativeAddress c.p.base 58 + 2#64)
  let effect58 := put staged58 .x12 (d)

  let q60 := put effect58 .PC (relativeAddress c.p.base 60)
  have sf58 := frameSet c frame .nextPC (relativeAddress c.p.base 58 + 2#64) (by simp [ScratchRegister])
  have ef58 := frameSet c sf58 .x12 (d) (by simp [ScratchRegister])
  have fr60 := frameSet c ef58 .PC (relativeAddress c.p.base 60) (by simp [ScratchRegister])
  have pc60 : q60.regs.get? .PC = some (relativeAddress c.p.base 60) := read_put _ .PC _
  have fetch58 : (fetch ()).run q58 = .ok (.F_RVC 0x6210) q58 := by
    rw [fetchAt c 58 (by decide) frame pc]
    rfl
  have exe58 : (executeSite (.C_LD (0, cr 4, cr 4))).run staged58 = .ok (.Retire_Success ()) effect58 := by
    have src12 : staged58.regs.get? .x12 = some (c.p.delayPtr) :=
      (read_put_other _ .nextPC .x12 _ (by decide)).trans delayAddr
    have read12 : (rX_bits (r 12)).run staged58 = .ok (c.p.delayPtr) staged58 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged58 .x12 _ src12]
    have access := readMapped c (r 12) (c.p.delayPtr) 0 (c.p.delayPtr) (by simp)
      (Or.inl (Or.inr (Or.inl rfl))) (c.delayExtent.1) sf58 (unchangedReadOnly c sf58 (Or.inr (Or.inl rfl))) read12
    change (execute_LOAD 0 (r 12) (r 12) false 8).run staged58 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged58 = .ok () staged58 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next58 : effect58.regs.get? .nextPC = some (relativeAddress c.p.base 60) := by
    simp [effect58, staged58, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step58 : (retireFetched executeSite).run q58 = .ok true q60 :=
    retire_compressed executeSite 0x6210 (.C_LD (0, cr 4, cr 4))
      (relativeAddress c.p.base 58) (relativeAddress c.p.base 60) pc fetch58
      (decode58 q58 (zca_of_frame frame c.misa)) exe58 next58
  have trace58 : Fetched c.p.base q58 [(relativeAddress c.p.base 58, some (c.p.delayPtr, 8), none)] q60 := by
    apply fetchedSite 58 _ pc _ step58
    simp only [observeAt, pc, bind, Option.bind, relativeDelta]
    simp [delayAddr, latestOffset, varianceOffset, smoothedOffset, flagsOffset, delayOffset, BitVec.add_assoc]
  have known60_10 : q60.regs.get? .x10 = some (c.p.conn) := by
    simpa only [q60, effect58, staged58, patchRegs, read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .x12 .x10 _ (by decide)] using conn
  have known60_12 : q60.regs.get? .x12 = some (d) := by
    simp only [q60, effect58, read_put_other _ .PC .x12 _ (by decide), read_put]

  let staged60 := put q60 .nextPC (relativeAddress c.p.base 60 + 4#64)
  let effect60 := put staged60 .x6 (flags)

  let q64 := put effect60 .PC (relativeAddress c.p.base 64)
  have sf60 := frameSet c fr60 .nextPC (relativeAddress c.p.base 60 + 4#64) (by simp [ScratchRegister])
  have ef60 := frameSet c sf60 .x6 (flags) (by simp [ScratchRegister])
  have fr64 := frameSet c ef60 .PC (relativeAddress c.p.base 64) (by simp [ScratchRegister])
  have pc64 : q64.regs.get? .PC = some (relativeAddress c.p.base 64) := read_put _ .PC _
  have fetch60 : (fetch ()).run q60 = .ok (.F_Base 0x04853303) q60 := by
    rw [fetchAt c 60 (by decide) fr60 pc60]
    simp only [highHalf, show 60 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe60 : (executeSite (.LOAD (72, r 10, r 6, false, 8))).run staged60 = .ok (.Retire_Success ()) effect60 := by
    have src10 : staged60.regs.get? .x10 = some (c.p.conn) :=
      (read_put_other _ .nextPC .x10 _ (by decide)).trans known60_10
    have read10 : (rX_bits (r 10)).run staged60 = .ok (c.p.conn) staged60 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged60 .x10 _ src10]
    have access := readMapped c (r 10) (c.p.conn) 72 (c.p.conn + flagsOffset) (by rfl)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (alignedOffset _ 72 c.stateExtent.1 (by decide)) sf60 (unchangedReadOnly c sf60 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) read10
    change (execute_LOAD 72 (r 10) (r 6) false 8).run staged60 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged60 = .ok () staged60 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next60 : effect60.regs.get? .nextPC = some (relativeAddress c.p.base 64) := by
    simp [effect60, staged60, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step60 : (retireFetched executeSite).run q60 = .ok true q64 :=
    retire_base executeSite 0x04853303 (.LOAD (72, r 10, r 6, false, 8))
      (relativeAddress c.p.base 60) (relativeAddress c.p.base 64) pc60 fetch60
      (decode60 q60 (landingDisabled c fr60)) exe60 next60
  have trace60 : Fetched c.p.base q60 [(relativeAddress c.p.base 60, some (c.p.conn + flagsOffset, 8), none)] q64 := by
    apply fetchedSite 60 _ pc60 _ step60
    simp only [observeAt, pc60, bind, Option.bind, relativeDelta]
    simp [known60_10, latestOffset, varianceOffset, smoothedOffset, flagsOffset, delayOffset, BitVec.add_assoc]
  have known64_10 : q64.regs.get? .x10 = some (c.p.conn) := by
    simpa only [q64, effect60, staged60, patchRegs, read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .x6 .x10 _ (by decide)] using known60_10
  have known64_12 : q64.regs.get? .x12 = some (d) := by
    simpa only [q64, effect60, staged60, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x6 .x12 _ (by decide)] using known60_12
  have known64_6 : q64.regs.get? .x6 = some (flags) := by
    simp only [q64, effect60, read_put_other _ .PC .x6 _ (by decide), read_put]

  let staged64 := put q64 .nextPC (relativeAddress c.p.base 64 + 4#64)
  let effect64 := put staged64 .x6 (masked)

  let q68 := put effect64 .PC (relativeAddress c.p.base 68)
  have sf64 := frameSet c fr64 .nextPC (relativeAddress c.p.base 64 + 4#64) (by simp [ScratchRegister])
  have ef64 := frameSet c sf64 .x6 (masked) (by simp [ScratchRegister])
  have fr68 := frameSet c ef64 .PC (relativeAddress c.p.base 68) (by simp [ScratchRegister])
  have pc68 : q68.regs.get? .PC = some (relativeAddress c.p.base 68) := read_put _ .PC _
  have fetch64 : (fetch ()).run q64 = .ok (.F_Base 0x00837313) q64 := by
    rw [fetchAt c 64 (by decide) fr64 pc64]
    simp only [highHalf, show 64 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe64 : (executeSite (.ITYPE (8, r 6, r 6, .ANDI))).run staged64 = .ok (.Retire_Success ()) effect64 := by
    have src6 : staged64.regs.get? .x6 = some (flags) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known64_6
    have read6 : (rX_bits (r 6)).run staged64 = .ok (flags) staged64 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged64 .x6 _ src6]
    change (execute_ITYPE 8 (r 6) (r 6) .ANDI).run staged64 = _
    simp only [execute_ITYPE, run_bind, run_pure, read6]
    rfl
  have next64 : effect64.regs.get? .nextPC = some (relativeAddress c.p.base 68) := by
    simp [effect64, staged64, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step64 : (retireFetched executeSite).run q64 = .ok true q68 :=
    retire_base executeSite 0x00837313 (.ITYPE (8, r 6, r 6, .ANDI))
      (relativeAddress c.p.base 64) (relativeAddress c.p.base 68) pc64 fetch64
      (decode64 q64 (landingDisabled c fr64)) exe64 next64
  have trace64 : Fetched c.p.base q64 [(relativeAddress c.p.base 64, none, none)] q68 := by
    apply fetchedSite 64 _ pc64 _ step64
    simp only [observeAt, pc64, bind, Option.bind, relativeDelta]
    rfl
  have known68_10 : q68.regs.get? .x10 = some (c.p.conn) := by
    simpa only [q68, effect64, staged64, patchRegs, read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .x6 .x10 _ (by decide)] using known64_10
  have known68_12 : q68.regs.get? .x12 = some (d) := by
    simpa only [q68, effect64, staged64, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x6 .x12 _ (by decide)] using known64_12
  have known68_6 : q68.regs.get? .x6 = some (masked) := by
    simp only [q68, effect64, read_put_other _ .PC .x6 _ (by decide), read_put]


  have prelude : Fetched c.p.base s [readEvent c 58 c.p.delayPtr, readEvent c 60 (c.p.conn + flagsOffset),
      pureEvent c 64] q68 := pushTrace trace58 (pushTrace trace60 (trace64))
  let staged68 := put q68 .nextPC (relativeAddress c.p.base 68 + 4#64)
  let effect68 := put staged68 .nextPC (relativeAddress c.p.base 86)
  let q72 := put staged68 .PC (relativeAddress c.p.base 72)
  let q86U := put effect68 .PC (relativeAddress c.p.base 86)
  have sf68 := frameSet c fr68 .nextPC (relativeAddress c.p.base 68 + 4#64) (by simp [ScratchRegister])
  have fr72 := frameSet c sf68 .PC (relativeAddress c.p.base 72) (by simp [ScratchRegister])
  have fr86U := frameSet c (frameSet c sf68 .nextPC (relativeAddress c.p.base 86) (by simp [ScratchRegister]))
    .PC (relativeAddress c.p.base 86) (by simp [ScratchRegister])
  have pc72 : q72.regs.get? .PC = some (relativeAddress c.p.base 72) := read_put _ .PC _
  have pc86U : q86U.regs.get? .PC = some (relativeAddress c.p.base 86) := read_put _ .PC _
  have ob68 : observeAt c.p.base q68 = some (pureEvent c 68) := by
    simp only [observeAt, pc68, bind, Option.bind, relativeDelta, pureEvent]
    rfl
  have fetch68 : (fetch ()).run q68 = .ok (.F_Base 0x00030963) q68 := by
    rw [fetchAt c 68 (by decide) fr68 pc68]
    simp only [highHalf, show 68 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe68 : (executeSite (.BTYPE (18,r 0,r 6,.BEQ))).run staged68 = .ok (.Retire_Success ())
      (if masked = 0 then effect68 else staged68) := by
    have hr : staged68.regs.get? .x6 = some masked :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known68_6
    have r6 : (rX_bits (r 6)).run staged68 = .ok masked staged68 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged68 .x6 _ hr]
    exact beqZeroEffect c masked 18 6 68 86 ((read_put_other _ .nextPC .PC _ (by decide)).trans pc68)
      r6 (branchOffset c 68 18 18 rfl) (by decide) sf68
  have f68 := twoWay 68 72 86 (masked = 0) 0x00030963 (.BTYPE (18,r 0,r 6,.BEQ))
    pc68 (relativeAdvance c.p.base 68 4) fetch68 (decode68 q68 (landingDisabled c fr68)) exe68 ob68
  have hEq : masked = 0 ↔ conf = false := rvMask flags
  cases hc : conf
  · have hc' : confirmedHandshake c = false := hc
    simp only [hc', Bool.false_eq_true, if_false, List.append_nil, cappedDelay]
    have f : Fetched c.p.base q68 [pureEvent c 68] q86U := by
      simpa only [hEq.mpr hc, if_true] using f68
    have keptstaged58 : RetainsRegs s staged58 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 58 + 2#64)
    have kepteffect58 : RetainsRegs s effect58 := keptstaged58.set .x12 (d)
    have keptq60 : RetainsRegs s q60 := kepteffect58.set .PC (relativeAddress c.p.base 60)
    have keptstaged60 : RetainsRegs s staged60 := keptq60.set .nextPC (relativeAddress c.p.base 60 + 4#64)
    have kepteffect60 : RetainsRegs s effect60 := keptstaged60.set .x6 (flags)
    have keptq64 : RetainsRegs s q64 := kepteffect60.set .PC (relativeAddress c.p.base 64)
    have keptstaged64 : RetainsRegs s staged64 := keptq64.set .nextPC (relativeAddress c.p.base 64 + 4#64)
    have kepteffect64 : RetainsRegs s effect64 := keptstaged64.set .x6 (masked)
    have keptq68 : RetainsRegs s q68 := kepteffect64.set .PC (relativeAddress c.p.base 68)
    have keptstaged68 : RetainsRegs s staged68 := keptq68.set .nextPC (relativeAddress c.p.base 68 + 4#64)
    have kepteffect68 : RetainsRegs s effect68 := keptstaged68.set .nextPC (relativeAddress c.p.base 86)
    have keptq86U : RetainsRegs s q86U := kepteffect68.set .PC (relativeAddress c.p.base 86)
    refine ⟨q86U, keptq86U, ?_, fr86U, pc86U, ?_, ?_, ?_⟩
    · exact pushTrace prelude f
    · simpa only [q86U, effect68, staged68, read_put_other _ .PC .x12 _ (by decide),
        read_put_other _ .nextPC .x12 _ (by decide)] using known68_12
    · simp only [q86U, effect68, staged68, q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58, putMem]
    · intro reg hp hn h6 h12 h13
      simp only [q86U, effect68, staged68, q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58, read_put_other _ .PC reg _ hp,
        read_put_other _ .nextPC reg _ hn, read_put_other _ .x6 reg _ h6, read_put_other _ .x12 reg _ h12]
  · have hc' : confirmedHandshake c = true := hc
    simp only [hc', if_true, cappedDelay]
    have hm : masked ≠ 0 := fun hm => Bool.noConfusion (hc.symm.trans (hEq.mp hm))
    have f : Fetched c.p.base q68 [pureEvent c 68] q72 := by
      simpa only [hm, if_false] using f68
    have r72_10 : q72.regs.get? .x10 = some c.p.conn := by
      simpa only [q72, staged68, read_put_other _ .PC .x10 _ (by decide),
        read_put_other _ .nextPC .x10 _ (by decide)] using known68_10
    have r72_12 : q72.regs.get? .x12 = some d := by
      simpa only [q72, staged68, read_put_other _ .PC .x12 _ (by decide),
        read_put_other _ .nextPC .x12 _ (by decide)] using known68_12


    let staged72 := put q72 .nextPC (relativeAddress c.p.base 72 + 4#64)
    let effect72 := put staged72 .x13 (c.p.conn + 2047)

    let q76 := put effect72 .PC (relativeAddress c.p.base 76)
    have sf72 := frameSet c fr72 .nextPC (relativeAddress c.p.base 72 + 4#64) (by simp [ScratchRegister])
    have ef72 := frameSet c sf72 .x13 (c.p.conn + 2047) (by simp [ScratchRegister])
    have fr76 := frameSet c ef72 .PC (relativeAddress c.p.base 76) (by simp [ScratchRegister])
    have pc76 : q76.regs.get? .PC = some (relativeAddress c.p.base 76) := read_put _ .PC _
    have fetch72 : (fetch ()).run q72 = .ok (.F_Base 0x7ff50693) q72 := by
      rw [fetchAt c 72 (by decide) fr72 pc72]
      simp only [highHalf, show 72 + 4 ≤ bytes.length by decide, if_pos]
      rfl
    have exe72 : (executeSite (.ITYPE (2047, r 10, r 13, .ADDI))).run staged72 = .ok (.Retire_Success ()) effect72 := by
      have src10 : staged72.regs.get? .x10 = some (c.p.conn) :=
        (read_put_other _ .nextPC .x10 _ (by decide)).trans r72_10
      have read10 : (rX_bits (r 10)).run staged72 = .ok (c.p.conn) staged72 := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged72 .x10 _ src10]
      change (execute_ITYPE 2047 (r 10) (r 13) .ADDI).run staged72 = _
      simp only [execute_ITYPE, run_bind, run_pure, read10]
      rfl
    have next72 : effect72.regs.get? .nextPC = some (relativeAddress c.p.base 76) := by
      simp [effect72, staged72, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step72 : (retireFetched executeSite).run q72 = .ok true q76 :=
      retire_base executeSite 0x7ff50693 (.ITYPE (2047, r 10, r 13, .ADDI))
        (relativeAddress c.p.base 72) (relativeAddress c.p.base 76) pc72 fetch72
        (decode72 q72 (landingDisabled c fr72)) exe72 next72
    have trace72 : Fetched c.p.base q72 [(relativeAddress c.p.base 72, none, none)] q76 := by
      apply fetchedSite 72 _ pc72 _ step72
      simp only [observeAt, pc72, bind, Option.bind, relativeDelta]
      rfl
    have known76_10 : q76.regs.get? .x10 = some (c.p.conn) := by
      simpa only [q76, effect72, staged72, patchRegs, read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .x13 .x10 _ (by decide)] using r72_10
    have known76_12 : q76.regs.get? .x12 = some (d) := by
      simpa only [q76, effect72, staged72, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x13 .x12 _ (by decide)] using r72_12
    have known76_13 : q76.regs.get? .x13 = some (c.p.conn + 2047) := by
      simp only [q76, effect72, read_put_other _ .PC .x13 _ (by decide), read_put]

    let staged76 := put q76 .nextPC (relativeAddress c.p.base 76 + 4#64)
    let effect76 := put staged76 .x6 (lim)

    let q80 := put effect76 .PC (relativeAddress c.p.base 80)
    have sf76 := frameSet c fr76 .nextPC (relativeAddress c.p.base 76 + 4#64) (by simp [ScratchRegister])
    have ef76 := frameSet c sf76 .x6 (lim) (by simp [ScratchRegister])
    have fr80 := frameSet c ef76 .PC (relativeAddress c.p.base 80) (by simp [ScratchRegister])
    have pc80 : q80.regs.get? .PC = some (relativeAddress c.p.base 80) := read_put _ .PC _
    have fetch76 : (fetch ()).run q76 = .ok (.F_Base 0x0316b303) q76 := by
      rw [fetchAt c 76 (by decide) fr76 pc76]
      simp only [highHalf, show 76 + 4 ≤ bytes.length by decide, if_pos]
      rfl
    have exe76 : (executeSite (.LOAD (49, r 13, r 6, false, 8))).run staged76 = .ok (.Retire_Success ()) effect76 := by
      have src13 : staged76.regs.get? .x13 = some (c.p.conn + 2047) :=
        (read_put_other _ .nextPC .x13 _ (by decide)).trans known76_13
      have read13 : (rX_bits (r 13)).run staged76 = .ok (c.p.conn + 2047) staged76 := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged76 .x13 _ src13]
      have access := readMapped c (r 13) (c.p.conn + 2047) 49 (c.p.conn + delayOffset) (by simp [delayOffset, BitVec.add_assoc])
        (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (alignedOffset _ 2096 c.stateExtent.1 (by decide)) sf76 (unchangedReadOnly c sf76 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) read13
      change (execute_LOAD 49 (r 13) (r 6) false 8).run staged76 = _
      have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
          "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged76 = .ok () staged76 := rfl
      simp only [execute_LOAD, run_bind, width]
      erw [access]
      change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
      rw [signed_word]
      rfl
    have next76 : effect76.regs.get? .nextPC = some (relativeAddress c.p.base 80) := by
      simp [effect76, staged76, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
    have step76 : (retireFetched executeSite).run q76 = .ok true q80 :=
      retire_base executeSite 0x0316b303 (.LOAD (49, r 13, r 6, false, 8))
        (relativeAddress c.p.base 76) (relativeAddress c.p.base 80) pc76 fetch76
        (decode76 q76 (landingDisabled c fr76)) exe76 next76
    have trace76 : Fetched c.p.base q76 [(relativeAddress c.p.base 76, some (c.p.conn + delayOffset, 8), none)] q80 := by
      apply fetchedSite 76 _ pc76 _ step76
      simp only [observeAt, pc76, bind, Option.bind, relativeDelta]
      simp [known76_13, latestOffset, varianceOffset, smoothedOffset, flagsOffset, delayOffset, BitVec.add_assoc]
    have known80_10 : q80.regs.get? .x10 = some (c.p.conn) := by
      simpa only [q80, effect76, staged76, patchRegs, read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .x6 .x10 _ (by decide)] using known76_10
    have known80_12 : q80.regs.get? .x12 = some (d) := by
      simpa only [q80, effect76, staged76, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x6 .x12 _ (by decide)] using known76_12
    have known80_13 : q80.regs.get? .x13 = some (c.p.conn + 2047) := by
      simpa only [q80, effect76, staged76, patchRegs, read_put_other _ .PC .x13 _ (by decide), read_put_other _ .nextPC .x13 _ (by decide), read_put_other _ .x6 .x13 _ (by decide)] using known76_13
    have known80_6 : q80.regs.get? .x6 = some (lim) := by
      simp only [q80, effect76, read_put_other _ .PC .x6 _ (by decide), read_put]


    have middle : Fetched c.p.base q72 [pureEvent c 72, readEvent c 76 (c.p.conn + delayOffset)] q80 :=
      pushTrace trace72 trace76
    let staged80 := put q80 .nextPC (relativeAddress c.p.base 80 + 4#64)
    let effect80 := put staged80 .nextPC (relativeAddress c.p.base 86)
    let q84 := put staged80 .PC (relativeAddress c.p.base 84)
    let q86Y := put effect80 .PC (relativeAddress c.p.base 86)
    have sf80 := frameSet c fr80 .nextPC (relativeAddress c.p.base 80 + 4#64) (by simp [ScratchRegister])
    have fr84 := frameSet c sf80 .PC (relativeAddress c.p.base 84) (by simp [ScratchRegister])
    have fr86Y := frameSet c (frameSet c sf80 .nextPC (relativeAddress c.p.base 86) (by simp [ScratchRegister]))
      .PC (relativeAddress c.p.base 86) (by simp [ScratchRegister])
    have pc84 : q84.regs.get? .PC = some (relativeAddress c.p.base 84) := read_put _ .PC _
    have pc86Y : q86Y.regs.get? .PC = some (relativeAddress c.p.base 86) := read_put _ .PC _
    have ob80 : observeAt c.p.base q80 = some (pureEvent c 80) := by
      simp only [observeAt, pc80, bind, Option.bind, relativeDelta,pureEvent]
      rfl
    have fetch80 : (fetch ()).run q80 = .ok (.F_Base 0x00666363) q80 := by
      rw [fetchAt c 80 (by decide) fr80 pc80]
      simp only [highHalf, show 80 + 4 ≤ bytes.length by decide, if_pos]
      rfl
    have exe80 : (executeSite (.BTYPE (6,r 6,r 12,.BLTU))).run staged80 = .ok (.Retire_Success ())
        (if d.toNat < lim.toNat then effect80 else staged80) := by
      have sa : staged80.regs.get? .x12 = some d :=
        (read_put_other _ .nextPC .x12 _ (by decide)).trans known80_12
      have sb : staged80.regs.get? .x6 = some lim :=
        (read_put_other _ .nextPC .x6 _ (by decide)).trans known80_6
      have ra : (rX_bits (r 12)).run staged80 = .ok d staged80 := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged80 .x12 _ sa]
      have rb : (rX_bits (r 6)).run staged80 = .ok lim staged80 := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged80 .x6 _ sb]
      exact bltuEffect c d lim 6 12 6 80 86 ((read_put_other _ .nextPC .PC _ (by decide)).trans pc80)
        ra rb (branchOffset c 80 6 6 rfl) (by decide) sf80
    have f80 := twoWay 80 84 86 (d.toNat < lim.toNat) 0x00666363 (.BTYPE (6,r 6,r 12,.BLTU))
      pc80 (relativeAdvance c.p.base 80 4) fetch80 (decode80 q80 (landingDisabled c fr80)) exe80 ob80
    by_cases h : d.toNat < lim.toNat
    · have h' : (delay c).toNat < (cap c).toNat := h
      simp only [h',if_true,List.append_nil,minWord]
      have finish : Fetched c.p.base q80 [pureEvent c 80] q86Y := by
        simpa only [h,if_true] using f80
      have keptstaged58 : RetainsRegs s staged58 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 58 + 2#64)
      have kepteffect58 : RetainsRegs s effect58 := keptstaged58.set .x12 (d)
      have keptq60 : RetainsRegs s q60 := kepteffect58.set .PC (relativeAddress c.p.base 60)
      have keptstaged60 : RetainsRegs s staged60 := keptq60.set .nextPC (relativeAddress c.p.base 60 + 4#64)
      have kepteffect60 : RetainsRegs s effect60 := keptstaged60.set .x6 (flags)
      have keptq64 : RetainsRegs s q64 := kepteffect60.set .PC (relativeAddress c.p.base 64)
      have keptstaged64 : RetainsRegs s staged64 := keptq64.set .nextPC (relativeAddress c.p.base 64 + 4#64)
      have kepteffect64 : RetainsRegs s effect64 := keptstaged64.set .x6 (masked)
      have keptq68 : RetainsRegs s q68 := kepteffect64.set .PC (relativeAddress c.p.base 68)
      have keptstaged68 : RetainsRegs s staged68 := keptq68.set .nextPC (relativeAddress c.p.base 68 + 4#64)
      have keptq72 : RetainsRegs s q72 := keptstaged68.set .PC (relativeAddress c.p.base 72)
      have keptstaged72 : RetainsRegs s staged72 := keptq72.set .nextPC (relativeAddress c.p.base 72 + 4#64)
      have kepteffect72 : RetainsRegs s effect72 := keptstaged72.set .x13 (c.p.conn + 2047)
      have keptq76 : RetainsRegs s q76 := kepteffect72.set .PC (relativeAddress c.p.base 76)
      have keptstaged76 : RetainsRegs s staged76 := keptq76.set .nextPC (relativeAddress c.p.base 76 + 4#64)
      have kepteffect76 : RetainsRegs s effect76 := keptstaged76.set .x6 (lim)
      have keptq80 : RetainsRegs s q80 := kepteffect76.set .PC (relativeAddress c.p.base 80)
      have keptstaged80 : RetainsRegs s staged80 := keptq80.set .nextPC (relativeAddress c.p.base 80 + 4#64)
      have kepteffect80 : RetainsRegs s effect80 := keptstaged80.set .nextPC (relativeAddress c.p.base 86)
      have keptq86Y : RetainsRegs s q86Y := kepteffect80.set .PC (relativeAddress c.p.base 86)
      refine ⟨q86Y, keptq86Y, ?_, fr86Y, pc86Y, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using pushTrace prelude (pushTrace f (pushTrace middle finish))
      · simpa only [q86Y,effect80,staged80,read_put_other _ .PC .x12 _ (by decide),
          read_put_other _ .nextPC .x12 _ (by decide)] using known80_12
      · simp only [q86Y,effect80,staged80,q80,effect76,staged76,q76,effect72,staged72,q72,q72,staged68,q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58,putMem]
      · intro reg hp hn e6 e12 e13
        simp only [q86Y,effect80,staged80,q80,effect76,staged76,q76,effect72,staged72,q72,q72,staged68,q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58,
          read_put_other _ .PC reg _ hp,read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x6 reg _ e6,read_put_other _ .x12 reg _ e12,read_put_other _ .x13 reg _ e13]
    · have h' : ¬ (delay c).toNat < (cap c).toNat := h
      simp only [h',if_false,minWord]
      have f80N : Fetched c.p.base q80 [pureEvent c 80] q84 := by
        simpa only [h,if_false] using f80
      have r84_6 : q84.regs.get? .x6 = some lim := by
        simpa only [q84,staged80,read_put_other _ .PC .x6 _ (by decide),
          read_put_other _ .nextPC .x6 _ (by decide)] using known80_6


      let staged84 := put q84 .nextPC (relativeAddress c.p.base 84 + 2#64)
      let effect84 := put staged84 .x12 (lim)

      let q86 := put effect84 .PC (relativeAddress c.p.base 86)
      have sf84 := frameSet c fr84 .nextPC (relativeAddress c.p.base 84 + 2#64) (by simp [ScratchRegister])
      have ef84 := frameSet c sf84 .x12 (lim) (by simp [ScratchRegister])
      have fr86 := frameSet c ef84 .PC (relativeAddress c.p.base 86) (by simp [ScratchRegister])
      have pc86 : q86.regs.get? .PC = some (relativeAddress c.p.base 86) := read_put _ .PC _
      have fetch84 : (fetch ()).run q84 = .ok (.F_RVC 0x861a) q84 := by
        rw [fetchAt c 84 (by decide) fr84 pc84]
        rfl
      have exe84 : (executeSite (.C_MV (r 12, r 6))).run staged84 = .ok (.Retire_Success ()) effect84 := by
        have read0 : (rX_bits (r 0)).run staged84 = .ok 0 staged84 := rfl
        have src6 : staged84.regs.get? .x6 = some (lim) :=
          (read_put_other _ .nextPC .x6 _ (by decide)).trans r84_6
        have read6 : (rX_bits (r 6)).run staged84 = .ok (lim) staged84 := by
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged84 .x6 _ src6]
        change (execute_RTYPE (r 6) (r 0) (r 12) .ADD).run staged84 = _
        simp only [execute_RTYPE, run_bind, run_pure, read0, read6]
        change (wX_bits (r 12) (0#64 + lim) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
        rw [BitVec.zero_add]
        rfl
      have next84 : effect84.regs.get? .nextPC = some (relativeAddress c.p.base 86) := by
        simp [effect84, staged84, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
      have step84 : (retireFetched executeSite).run q84 = .ok true q86 :=
        retire_compressed executeSite 0x861a (.C_MV (r 12, r 6))
          (relativeAddress c.p.base 84) (relativeAddress c.p.base 86) pc84 fetch84
          (decode84 q84 (zca_of_frame fr84 c.misa)) exe84 next84
      have trace84 : Fetched c.p.base q84 [(relativeAddress c.p.base 84, none, none)] q86 := by
        apply fetchedSite 84 _ pc84 _ step84
        simp only [observeAt, pc84, bind, Option.bind, relativeDelta]
        rfl
      have known86_6 : q86.regs.get? .x6 = some (lim) := by
        simpa only [q86, effect84, staged84, patchRegs, read_put_other _ .PC .x6 _ (by decide), read_put_other _ .nextPC .x6 _ (by decide), read_put_other _ .x12 .x6 _ (by decide)] using r84_6
      have known86_12 : q86.regs.get? .x12 = some (lim) := by
        simp only [q86, effect84, read_put_other _ .PC .x12 _ (by decide), read_put]


      have keptstaged58 : RetainsRegs s staged58 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 58 + 2#64)
      have kepteffect58 : RetainsRegs s effect58 := keptstaged58.set .x12 (d)
      have keptq60 : RetainsRegs s q60 := kepteffect58.set .PC (relativeAddress c.p.base 60)
      have keptstaged60 : RetainsRegs s staged60 := keptq60.set .nextPC (relativeAddress c.p.base 60 + 4#64)
      have kepteffect60 : RetainsRegs s effect60 := keptstaged60.set .x6 (flags)
      have keptq64 : RetainsRegs s q64 := kepteffect60.set .PC (relativeAddress c.p.base 64)
      have keptstaged64 : RetainsRegs s staged64 := keptq64.set .nextPC (relativeAddress c.p.base 64 + 4#64)
      have kepteffect64 : RetainsRegs s effect64 := keptstaged64.set .x6 (masked)
      have keptq68 : RetainsRegs s q68 := kepteffect64.set .PC (relativeAddress c.p.base 68)
      have keptstaged68 : RetainsRegs s staged68 := keptq68.set .nextPC (relativeAddress c.p.base 68 + 4#64)
      have keptq72 : RetainsRegs s q72 := keptstaged68.set .PC (relativeAddress c.p.base 72)
      have keptstaged72 : RetainsRegs s staged72 := keptq72.set .nextPC (relativeAddress c.p.base 72 + 4#64)
      have kepteffect72 : RetainsRegs s effect72 := keptstaged72.set .x13 (c.p.conn + 2047)
      have keptq76 : RetainsRegs s q76 := kepteffect72.set .PC (relativeAddress c.p.base 76)
      have keptstaged76 : RetainsRegs s staged76 := keptq76.set .nextPC (relativeAddress c.p.base 76 + 4#64)
      have kepteffect76 : RetainsRegs s effect76 := keptstaged76.set .x6 (lim)
      have keptq80 : RetainsRegs s q80 := kepteffect76.set .PC (relativeAddress c.p.base 80)
      have keptstaged80 : RetainsRegs s staged80 := keptq80.set .nextPC (relativeAddress c.p.base 80 + 4#64)
      have keptq84 : RetainsRegs s q84 := keptstaged80.set .PC (relativeAddress c.p.base 84)
      have keptstaged84 : RetainsRegs s staged84 := keptq84.set .nextPC (relativeAddress c.p.base 84 + 2#64)
      have kepteffect84 : RetainsRegs s effect84 := keptstaged84.set .x12 (lim)
      have keptq86 : RetainsRegs s q86 := kepteffect84.set .PC (relativeAddress c.p.base 86)
      refine ⟨q86, keptq86, ?_, fr86, pc86, known86_12, ?_, ?_⟩
      · simpa only [List.append_assoc,pureEvent] using pushTrace prelude
          (pushTrace f (pushTrace middle (pushTrace f80N trace84)))
      · simp only [q86,effect84,staged84,q84,q84,staged80,q80,effect76,staged76,q76,effect72,staged72,q72,q72,staged68,q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58,putMem]
      · intro reg hp hn e6 e12 e13
        simp only [q86,effect84,staged84,q84,q84,staged80,q80,effect76,staged76,q76,effect72,staged72,q72,q72,staged68,q68,effect64,staged64,q64,effect60,staged60,q60,effect58,staged58,q58,
          read_put_other _ .PC reg _ hp,read_put_other _ .nextPC reg _ hn,
          read_put_other _ .x6 reg _ e6,read_put_other _ .x12 reg _ e12,read_put_other _ .x13 reg _ e13]


private theorem repeatedDelayAdjust (c : Context) (s : RAMMachine) (low capped : Word)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 86))
    (loReg : s.regs.get? .x5 = some low) (dReg : s.regs.get? .x12 = some capped)
    (sampleReg : s.regs.get? .x11 = some (latest c)) :
    let sample := latest c
    let adjusted := adjustedSample sample low capped
    ∃ t, RetainsRegs s t ∧ Fetched c.p.base s ([pureEvent c 86, pureEvent c 90] ++
      (if (sample - low).toNat < capped.toNat then [] else [pureEvent c 94])) t ∧
      ProtectedFrame c.footprint c.p.entry t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 96) ∧
      t.regs.get? .x11 = some adjusted ∧ t.mem = s.mem ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x6 → reg ≠ .x11 →
        t.regs.get? reg = s.regs.get? reg := by
  let s0 := latest c
  let budget := s0 - low
  let adjusted := adjustedSample s0 low capped
  let q86 := s

  let staged86 := put q86 .nextPC (relativeAddress c.p.base 86 + 4#64)
  let effect86 := put staged86 .x6 (budget)

  let q90 := put effect86 .PC (relativeAddress c.p.base 90)
  have sf86 := frameSet c frame .nextPC (relativeAddress c.p.base 86 + 4#64) (by simp [ScratchRegister])
  have ef86 := frameSet c sf86 .x6 (budget) (by simp [ScratchRegister])
  have fr90 := frameSet c ef86 .PC (relativeAddress c.p.base 90) (by simp [ScratchRegister])
  have pc90 : q90.regs.get? .PC = some (relativeAddress c.p.base 90) := read_put _ .PC _
  have fetch86 : (fetch ()).run q86 = .ok (.F_Base 0x40558333) q86 := by
    rw [fetchAt c 86 (by decide) frame pc]
    simp only [highHalf, show 86 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe86 : (executeSite (.RTYPE (r 5, r 11, r 6, .SUB))).run staged86 = .ok (.Retire_Success ()) effect86 := by
    have src5 : staged86.regs.get? .x5 = some (low) :=
      (read_put_other _ .nextPC .x5 _ (by decide)).trans loReg
    have read5 : (rX_bits (r 5)).run staged86 = .ok (low) staged86 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged86 .x5 _ src5]
    have src11 : staged86.regs.get? .x11 = some (s0) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans sampleReg
    have read11 : (rX_bits (r 11)).run staged86 = .ok (s0) staged86 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged86 .x11 _ src11]
    change (execute_RTYPE (r 5) (r 11) (r 6) .SUB).run staged86 = _
    simp only [execute_RTYPE, run_bind, run_pure, read5, read11]
    rfl
  have next86 : effect86.regs.get? .nextPC = some (relativeAddress c.p.base 90) := by
    simp [effect86, staged86, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step86 : (retireFetched executeSite).run q86 = .ok true q90 :=
    retire_base executeSite 0x40558333 (.RTYPE (r 5, r 11, r 6, .SUB))
      (relativeAddress c.p.base 86) (relativeAddress c.p.base 90) pc fetch86
      (decode86 q86 (landingDisabled c frame)) exe86 next86
  have trace86 : Fetched c.p.base q86 [(relativeAddress c.p.base 86, none, none)] q90 := by
    apply fetchedSite 86 _ pc _ step86
    simp only [observeAt, pc, bind, Option.bind, relativeDelta]
    rfl
  have known90_5 : q90.regs.get? .x5 = some (low) := by
    simpa only [q90, effect86, staged86, patchRegs, read_put_other _ .PC .x5 _ (by decide), read_put_other _ .nextPC .x5 _ (by decide), read_put_other _ .x6 .x5 _ (by decide)] using loReg
  have known90_12 : q90.regs.get? .x12 = some (capped) := by
    simpa only [q90, effect86, staged86, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x6 .x12 _ (by decide)] using dReg
  have known90_11 : q90.regs.get? .x11 = some (s0) := by
    simpa only [q90, effect86, staged86, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x6 .x11 _ (by decide)] using sampleReg
  have known90_6 : q90.regs.get? .x6 = some (budget) := by
    simp only [q90, effect86, read_put_other _ .PC .x6 _ (by decide), read_put]
  have pre : Fetched c.p.base s [pureEvent c 86] q90 := trace86

  let staged90 := put q90 .nextPC (relativeAddress c.p.base 90 + 4#64)
  let effect90 := put staged90 .nextPC (relativeAddress c.p.base 96)
  let q94 := put staged90 .PC (relativeAddress c.p.base 94)
  let q96Taken := put effect90 .PC (relativeAddress c.p.base 96)
  have sf := frameSet c fr90 .nextPC (relativeAddress c.p.base 90 + 4#64) (by simp [ScratchRegister])
  have fr94 := frameSet c sf .PC (relativeAddress c.p.base 94) (by simp [ScratchRegister])
  have frTaken := frameSet c (frameSet c sf .nextPC (relativeAddress c.p.base 96) (by simp [ScratchRegister]))
    .PC (relativeAddress c.p.base 96) (by simp [ScratchRegister])
  have pc94 : q94.regs.get? .PC = some (relativeAddress c.p.base 94) := read_put _ .PC _
  have pcTaken : q96Taken.regs.get? .PC = some (relativeAddress c.p.base 96) := read_put _ .PC _
  have fetchBranch : (fetch ()).run q90 = .ok (.F_Base 0x00c36363) q90 := by
    rw [fetchAt c 90 (by decide) fr90 pc90]
    simp only [highHalf, show 90 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exeBranch : (executeSite (.BTYPE (6, r 12, r 6, .BLTU))).run staged90 = .ok (.Retire_Success ())
      (if budget.toNat < capped.toNat then effect90 else staged90) := by
    have pa : staged90.regs.get? .x6 = some (budget) :=
      (read_put_other _ .nextPC .x6 _ (by decide)).trans known90_6
    have pb : staged90.regs.get? .x12 = some (capped) :=
      (read_put_other _ .nextPC .x12 _ (by decide)).trans known90_12
    have r1 : (rX_bits (r 6)).run staged90 = .ok (budget) staged90 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged90 .x6 _ pa]
    have r2 : (rX_bits (r 12)).run staged90 = .ok (capped) staged90 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged90 .x12 _ pb]
    exact bltuEffect c budget capped 6 6 12 90 96 ((read_put_other _ .nextPC .PC _ (by decide)).trans pc90)
      r1 r2 (branchOffset c 90 6 6 rfl) (by decide) sf

  have observation : observeAt c.p.base q90 = some (pureEvent c 90) := by
    simp only [observeAt,pc90,bind,Option.bind,relativeDelta,pureEvent]
    rfl
  have branch := twoWay 90 94 96 (budget.toNat < capped.toNat) 0x00c36363 (.BTYPE (6, r 12, r 6, .BLTU))
    pc90 (relativeAdvance c.p.base 90 4) fetchBranch (decode90 q90 (landingDisabled c fr90))
    exeBranch observation
  have optional_11 : q94.regs.get? .x11 = some (s0) := by
    simpa only [q94,staged90,read_put_other _ .PC .x11 _ (by decide),
      read_put_other _ .nextPC .x11 _ (by decide)] using known90_11
  have optional_12 : q94.regs.get? .x12 = some (capped) := by
    simpa only [q94,staged90,read_put_other _ .PC .x12 _ (by decide),
      read_put_other _ .nextPC .x12 _ (by decide)] using known90_12

  let staged94 := put q94 .nextPC (relativeAddress c.p.base 94 + 2#64)
  let effect94 := put staged94 .x11 (s0 - capped)

  let q96 := put effect94 .PC (relativeAddress c.p.base 96)
  have sf94 := frameSet c fr94 .nextPC (relativeAddress c.p.base 94 + 2#64) (by simp [ScratchRegister])
  have ef94 := frameSet c sf94 .x11 (s0 - capped) (by simp [ScratchRegister])
  have fr96 := frameSet c ef94 .PC (relativeAddress c.p.base 96) (by simp [ScratchRegister])
  have pc96 : q96.regs.get? .PC = some (relativeAddress c.p.base 96) := read_put _ .PC _
  have fetch94 : (fetch ()).run q94 = .ok (.F_RVC 0x8d91) q94 := by
    rw [fetchAt c 94 (by decide) fr94 pc94]
    rfl
  have exe94 : (executeSite (.C_SUB (cr 3, cr 4))).run staged94 = .ok (.Retire_Success ()) effect94 := by
    have src11 : staged94.regs.get? .x11 = some (s0) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans optional_11
    have read11 : (rX_bits (r 11)).run staged94 = .ok (s0) staged94 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged94 .x11 _ src11]
    have src12 : staged94.regs.get? .x12 = some (capped) :=
      (read_put_other _ .nextPC .x12 _ (by decide)).trans optional_12
    have read12 : (rX_bits (r 12)).run staged94 = .ok (capped) staged94 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged94 .x12 _ src12]
    change (execute_RTYPE (r 12) (r 11) (r 11) .SUB).run staged94 = _
    simp only [execute_RTYPE, run_bind, run_pure, read11, read12]
    rfl
  have next94 : effect94.regs.get? .nextPC = some (relativeAddress c.p.base 96) := by
    simp [effect94, staged94, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step94 : (retireFetched executeSite).run q94 = .ok true q96 :=
    retire_compressed executeSite 0x8d91 (.C_SUB (cr 3, cr 4))
      (relativeAddress c.p.base 94) (relativeAddress c.p.base 96) pc94 fetch94
      (decode94 q94 (zca_of_frame fr94 c.misa)) exe94 next94
  have trace94 : Fetched c.p.base q94 [(relativeAddress c.p.base 94, none, none)] q96 := by
    apply fetchedSite 94 _ pc94 _ step94
    simp only [observeAt, pc94, bind, Option.bind, relativeDelta]
    rfl
  have known96_12 : q96.regs.get? .x12 = some (capped) := by
    simpa only [q96, effect94, staged94, patchRegs, read_put_other _ .PC .x12 _ (by decide), read_put_other _ .nextPC .x12 _ (by decide), read_put_other _ .x11 .x12 _ (by decide)] using optional_12
  have known96_11 : q96.regs.get? .x11 = some (s0 - capped) := by
    simp only [q96, effect94, read_put_other _ .PC .x11 _ (by decide), read_put]

  let q96Both := if budget.toNat < capped.toNat then q96Taken else q96
  have frameEnd : ProtectedFrame c.footprint c.p.entry q96Both := by
    by_cases h : budget.toNat < capped.toNat <;> simp only [q96Both,h,if_true,if_false]
    · exact frTaken
    · exact fr96
  have pcEnd : q96Both.regs.get? .PC = some (relativeAddress c.p.base 96) := by
    by_cases h : budget.toNat < capped.toNat <;> simp only [q96Both,h,if_true,if_false,pcTaken,pc96]
  have mainReg : q96Both.regs.get? .x11 = some (adjusted) := by
    by_cases h : budget.toNat < capped.toNat <;> simp only [q96Both,h,if_true,if_false]
    · have oldVal : q96Taken.regs.get? .x11 = some (s0) := by
        simpa only [q96Taken,effect90,staged90,read_put_other _ .PC .x11 _ (by decide),
          read_put_other _ .nextPC .x11 _ (by decide)] using known90_11
      rw [oldVal]
      simp only [adjusted, adjustedSample, budget, h, if_true, if_false]
    · rw [known96_11]
      simp only [adjusted, adjustedSample, budget, h, if_true, if_false]
  have memEnd : q96Both.mem = s.mem := by
    by_cases h : budget.toNat < capped.toNat <;> simp only [q96Both,h,if_true,if_false,
      q96Taken,effect90,q96,effect94,staged94,q94,staged90,q90,effect86,staged86,q86,putMem]
  have keepEnd (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (h6 : reg ≠ .x6) (h11 : reg ≠ .x11) : q96Both.regs.get? reg = s.regs.get? reg := by
    by_cases h : budget.toNat < capped.toNat <;> simp only [q96Both,h,if_true,if_false,q96Taken,effect90,q96,effect94,staged94,q94,staged90,q90,effect86,staged86,q86,
      read_put_other _ .PC reg _ hp,read_put_other _ .nextPC reg _ hn,read_put_other _ .x6 reg _ h6,read_put_other _ .x11 reg _ h11]
  have trace : Fetched c.p.base s ([pureEvent c 86] ++ [pureEvent c 90] ++
      (if budget.toNat < capped.toNat then [] else [pureEvent c 94])) q96Both := by
    by_cases h : budget.toNat < capped.toNat
    · simp only [q96Both,h,if_true,List.append_nil]
      have f : Fetched c.p.base q90 [pureEvent c 90] q96Taken := by
        simpa only [h,if_true] using branch
      exact pushTrace pre f
    · simp only [q96Both,h,if_false,List.append_assoc]
      have f : Fetched c.p.base q90 [pureEvent c 90] q94 := by
        simpa only [h,if_false] using branch
      exact pushTrace pre (pushTrace f trace94)

  have keptstaged86 : RetainsRegs s staged86 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 86 + 4#64)
  have kepteffect86 : RetainsRegs s effect86 := keptstaged86.set .x6 (budget)
  have keptq90 : RetainsRegs s q90 := kepteffect86.set .PC (relativeAddress c.p.base 90)
  have keptstaged90 : RetainsRegs s staged90 := keptq90.set .nextPC (relativeAddress c.p.base 90 + 4#64)
  have kepteffect90 : RetainsRegs s effect90 := keptstaged90.set .nextPC (relativeAddress c.p.base 96)
  have keptq96Taken : RetainsRegs s q96Taken := kepteffect90.set .PC (relativeAddress c.p.base 96)
  have keptq94 : RetainsRegs s q94 := keptstaged90.set .PC (relativeAddress c.p.base 94)
  have keptstaged94 : RetainsRegs s staged94 := keptq94.set .nextPC (relativeAddress c.p.base 94 + 2#64)
  have kepteffect94 : RetainsRegs s effect94 := keptstaged94.set .x11 (s0 - capped)
  have keptq96 : RetainsRegs s q96 := kepteffect94.set .PC (relativeAddress c.p.base 96)
  have keptq96Both : RetainsRegs s q96Both := retainsChoice keptq96Taken keptq96
  exact ⟨q96Both, keptq96Both, trace, frameEnd, pcEnd, mainReg, memEnd, keepEnd⟩


private theorem repeatedDifference (c : Context) (s : RAMMachine) (adjusted : Word)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 96))
    (base : s.regs.get? .x14 = some (c.p.conn + latestOffset))
    (sampleReg : s.regs.get? .x11 = some adjusted)
    (unchanged : WordUnchanged c.p.entry s (c.physical smoothedOffset)) :
    let old := (before c).smoothed
    let delta := difference old adjusted
    ∃ t, RetainsRegs s t ∧ Fetched c.p.base s ([readEvent c 96 (c.p.conn + smoothedOffset), pureEvent c 98, pureEvent c 102] ++
      (if old.toNat < adjusted.toNat then [pureEvent c 106] else [])) t ∧
      ProtectedFrame c.footprint c.p.entry t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 110) ∧
      t.regs.get? .x15 = some old ∧ t.regs.get? .x16 = some delta ∧ t.mem = s.mem ∧
      ∀ reg, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x15 → reg ≠ .x16 →
        t.regs.get? reg = s.regs.get? reg := by
  let old := (before c).smoothed
  let signed := old - adjusted
  let delta := difference old adjusted
  let q96 := s

  let staged96 := put q96 .nextPC (relativeAddress c.p.base 96 + 2#64)
  let effect96 := put staged96 .x15 (old)

  let q98 := put effect96 .PC (relativeAddress c.p.base 98)
  have sf96 := frameSet c frame .nextPC (relativeAddress c.p.base 96 + 2#64) (by simp [ScratchRegister])
  have ef96 := frameSet c sf96 .x15 (old) (by simp [ScratchRegister])
  have fr98 := frameSet c ef96 .PC (relativeAddress c.p.base 98) (by simp [ScratchRegister])
  have pc98 : q98.regs.get? .PC = some (relativeAddress c.p.base 98) := read_put _ .PC _
  have fetch96 : (fetch ()).run q96 = .ok (.F_RVC 0x6b1c) q96 := by
    rw [fetchAt c 96 (by decide) frame pc]
    rfl
  have exe96 : (executeSite (.C_LD (2, cr 6, cr 7))).run staged96 = .ok (.Retire_Success ()) effect96 := by
    have src14 : staged96.regs.get? .x14 = some (c.p.conn + latestOffset) :=
      (read_put_other _ .nextPC .x14 _ (by decide)).trans base
    have read14 : (rX_bits (r 14)).run staged96 = .ok (c.p.conn + latestOffset) staged96 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged96 .x14 _ src14]
    have access := readMapped c (r 14) (c.p.conn + latestOffset) 16 (c.p.conn + smoothedOffset) (by simp [latestOffset,smoothedOffset,BitVec.add_assoc])
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (alignedOffset _ 2272 c.stateExtent.1 (by decide)) sf96
      (by simpa only [c.smoothedBacking] using unchangedOfMem (s := staged96) rfl unchanged) read14
    change (execute_LOAD 16 (r 14) (r 15) false 8).run staged96 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged96 = .ok () staged96 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next96 : effect96.regs.get? .nextPC = some (relativeAddress c.p.base 98) := by
    simp [effect96, staged96, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step96 : (retireFetched executeSite).run q96 = .ok true q98 :=
    retire_compressed executeSite 0x6b1c (.C_LD (2, cr 6, cr 7))
      (relativeAddress c.p.base 96) (relativeAddress c.p.base 98) pc fetch96
      (decode96 q96 (zca_of_frame frame c.misa)) exe96 next96
  have trace96 : Fetched c.p.base q96 [(relativeAddress c.p.base 96, some (c.p.conn + smoothedOffset, 8), none)] q98 := by
    apply fetchedSite 96 _ pc _ step96
    simp only [observeAt, pc, bind, Option.bind, relativeDelta]
    simp [base, latestOffset, varianceOffset, smoothedOffset, flagsOffset, delayOffset, BitVec.add_assoc]
  have known98_14 : q98.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q98, effect96, staged96, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x15 .x14 _ (by decide)] using base
  have known98_11 : q98.regs.get? .x11 = some (adjusted) := by
    simpa only [q98, effect96, staged96, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x15 .x11 _ (by decide)] using sampleReg
  have known98_15 : q98.regs.get? .x15 = some (old) := by
    simp only [q98, effect96, read_put_other _ .PC .x15 _ (by decide), read_put]

  let staged98 := put q98 .nextPC (relativeAddress c.p.base 98 + 4#64)
  let effect98 := put staged98 .x16 (signed)

  let q102 := put effect98 .PC (relativeAddress c.p.base 102)
  have sf98 := frameSet c fr98 .nextPC (relativeAddress c.p.base 98 + 4#64) (by simp [ScratchRegister])
  have ef98 := frameSet c sf98 .x16 (signed) (by simp [ScratchRegister])
  have fr102 := frameSet c ef98 .PC (relativeAddress c.p.base 102) (by simp [ScratchRegister])
  have pc102 : q102.regs.get? .PC = some (relativeAddress c.p.base 102) := read_put _ .PC _
  have fetch98 : (fetch ()).run q98 = .ok (.F_Base 0x40b78833) q98 := by
    rw [fetchAt c 98 (by decide) fr98 pc98]
    simp only [highHalf, show 98 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe98 : (executeSite (.RTYPE (r 11, r 15, r 16, .SUB))).run staged98 = .ok (.Retire_Success ()) effect98 := by
    have src11 : staged98.regs.get? .x11 = some (adjusted) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans known98_11
    have read11 : (rX_bits (r 11)).run staged98 = .ok (adjusted) staged98 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged98 .x11 _ src11]
    have src15 : staged98.regs.get? .x15 = some (old) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known98_15
    have read15 : (rX_bits (r 15)).run staged98 = .ok (old) staged98 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged98 .x15 _ src15]
    change (execute_RTYPE (r 11) (r 15) (r 16) .SUB).run staged98 = _
    simp only [execute_RTYPE, run_bind, run_pure, read11, read15]
    rfl
  have next98 : effect98.regs.get? .nextPC = some (relativeAddress c.p.base 102) := by
    simp [effect98, staged98, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step98 : (retireFetched executeSite).run q98 = .ok true q102 :=
    retire_base executeSite 0x40b78833 (.RTYPE (r 11, r 15, r 16, .SUB))
      (relativeAddress c.p.base 98) (relativeAddress c.p.base 102) pc98 fetch98
      (decode98 q98 (landingDisabled c fr98)) exe98 next98
  have trace98 : Fetched c.p.base q98 [(relativeAddress c.p.base 98, none, none)] q102 := by
    apply fetchedSite 98 _ pc98 _ step98
    simp only [observeAt, pc98, bind, Option.bind, relativeDelta]
    rfl
  have known102_14 : q102.regs.get? .x14 = some (c.p.conn + latestOffset) := by
    simpa only [q102, effect98, staged98, patchRegs, read_put_other _ .PC .x14 _ (by decide), read_put_other _ .nextPC .x14 _ (by decide), read_put_other _ .x16 .x14 _ (by decide)] using known98_14
  have known102_11 : q102.regs.get? .x11 = some (adjusted) := by
    simpa only [q102, effect98, staged98, patchRegs, read_put_other _ .PC .x11 _ (by decide), read_put_other _ .nextPC .x11 _ (by decide), read_put_other _ .x16 .x11 _ (by decide)] using known98_11
  have known102_15 : q102.regs.get? .x15 = some (old) := by
    simpa only [q102, effect98, staged98, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x16 .x15 _ (by decide)] using known98_15
  have known102_16 : q102.regs.get? .x16 = some (signed) := by
    simp only [q102, effect98, read_put_other _ .PC .x16 _ (by decide), read_put]
  have pre : Fetched c.p.base s [readEvent c 96 (c.p.conn + smoothedOffset), pureEvent c 98] q102 := pushTrace trace96 (trace98)

  let staged102 := put q102 .nextPC (relativeAddress c.p.base 102 + 4#64)
  let effect102 := put staged102 .nextPC (relativeAddress c.p.base 110)
  let q106 := put staged102 .PC (relativeAddress c.p.base 106)
  let q110Taken := put effect102 .PC (relativeAddress c.p.base 110)
  have sf := frameSet c fr102 .nextPC (relativeAddress c.p.base 102 + 4#64) (by simp [ScratchRegister])
  have fr106 := frameSet c sf .PC (relativeAddress c.p.base 106) (by simp [ScratchRegister])
  have frTaken := frameSet c (frameSet c sf .nextPC (relativeAddress c.p.base 110) (by simp [ScratchRegister]))
    .PC (relativeAddress c.p.base 110) (by simp [ScratchRegister])
  have pc106 : q106.regs.get? .PC = some (relativeAddress c.p.base 106) := read_put _ .PC _
  have pcTaken : q110Taken.regs.get? .PC = some (relativeAddress c.p.base 110) := read_put _ .PC _
  have fetchBranch : (fetch ()).run q102 = .ok (.F_Base 0x00b7f463) q102 := by
    rw [fetchAt c 102 (by decide) fr102 pc102]
    simp only [highHalf, show 102 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exeBranch : (executeSite (.BTYPE (8, r 11, r 15, .BGEU))).run staged102 = .ok (.Retire_Success ())
      (if ¬ old.toNat < adjusted.toNat then effect102 else staged102) := by
    have pa : staged102.regs.get? .x15 = some (old) :=
      (read_put_other _ .nextPC .x15 _ (by decide)).trans known102_15
    have pb : staged102.regs.get? .x11 = some (adjusted) :=
      (read_put_other _ .nextPC .x11 _ (by decide)).trans known102_11
    have r1 : (rX_bits (r 15)).run staged102 = .ok (old) staged102 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged102 .x15 _ pa]
    have r2 : (rX_bits (r 11)).run staged102 = .ok (adjusted) staged102 := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged102 .x11 _ pb]
    have e := bgeuEffect c old adjusted 8 15 11 102 110 ((read_put_other _ .nextPC .PC _ (by decide)).trans pc102)
      r1 r2 (branchOffset c 102 8 8 rfl) (by decide) sf
    by_cases h : old.toNat < adjusted.toNat <;> simpa only [h, if_true, if_false, not_true_eq_false, not_false_eq_true] using e

  have observation : observeAt c.p.base q102 = some (pureEvent c 102) := by
    simp only [observeAt,pc102,bind,Option.bind,relativeDelta,pureEvent]
    rfl
  have branch := twoWay 102 106 110 (¬ old.toNat < adjusted.toNat) 0x00b7f463 (.BTYPE (8, r 11, r 15, .BGEU))
    pc102 (relativeAdvance c.p.base 102 4) fetchBranch (decode102 q102 (landingDisabled c fr102))
    exeBranch observation
  have optional_15 : q106.regs.get? .x15 = some (old) := by
    simpa only [q106,staged102,read_put_other _ .PC .x15 _ (by decide),
      read_put_other _ .nextPC .x15 _ (by decide)] using known102_15
  have optional_16 : q106.regs.get? .x16 = some (signed) := by
    simpa only [q106,staged102,read_put_other _ .PC .x16 _ (by decide),
      read_put_other _ .nextPC .x16 _ (by decide)] using known102_16

  let staged106 := put q106 .nextPC (relativeAddress c.p.base 106 + 4#64)
  let effect106 := put staged106 .x16 (adjusted - old)

  let q110 := put effect106 .PC (relativeAddress c.p.base 110)
  have sf106 := frameSet c fr106 .nextPC (relativeAddress c.p.base 106 + 4#64) (by simp [ScratchRegister])
  have ef106 := frameSet c sf106 .x16 (adjusted - old) (by simp [ScratchRegister])
  have fr110 := frameSet c ef106 .PC (relativeAddress c.p.base 110) (by simp [ScratchRegister])
  have pc110 : q110.regs.get? .PC = some (relativeAddress c.p.base 110) := read_put _ .PC _
  have fetch106 : (fetch ()).run q106 = .ok (.F_Base 0x41000833) q106 := by
    rw [fetchAt c 106 (by decide) fr106 pc106]
    simp only [highHalf, show 106 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe106 : (executeSite (.RTYPE (r 16, r 0, r 16, .SUB))).run staged106 = .ok (.Retire_Success ()) effect106 := by
    have read0 : (rX_bits (r 0)).run staged106 = .ok 0 staged106 := rfl
    have src16 : staged106.regs.get? .x16 = some (signed) :=
      (read_put_other _ .nextPC .x16 _ (by decide)).trans optional_16
    have read16 : (rX_bits (r 16)).run staged106 = .ok (signed) staged106 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged106 .x16 _ src16]
    change (execute_RTYPE (r 16) (r 0) (r 16) .SUB).run staged106 = _
    simp only [execute_RTYPE, run_bind, run_pure, read0, read16]
    have neg : 0#64 - signed = adjusted - old := by
      dsimp only [signed]
      simp only [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    change (wX_bits (r 16) (0#64 - signed) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [neg]
    rfl
  have next106 : effect106.regs.get? .nextPC = some (relativeAddress c.p.base 110) := by
    simp [effect106, staged106, patchRegs, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step106 : (retireFetched executeSite).run q106 = .ok true q110 :=
    retire_base executeSite 0x41000833 (.RTYPE (r 16, r 0, r 16, .SUB))
      (relativeAddress c.p.base 106) (relativeAddress c.p.base 110) pc106 fetch106
      (decode106 q106 (landingDisabled c fr106)) exe106 next106
  have trace106 : Fetched c.p.base q106 [(relativeAddress c.p.base 106, none, none)] q110 := by
    apply fetchedSite 106 _ pc106 _ step106
    simp only [observeAt, pc106, bind, Option.bind, relativeDelta]
    rfl
  have known110_15 : q110.regs.get? .x15 = some (old) := by
    simpa only [q110, effect106, staged106, patchRegs, read_put_other _ .PC .x15 _ (by decide), read_put_other _ .nextPC .x15 _ (by decide), read_put_other _ .x16 .x15 _ (by decide)] using optional_15
  have known110_16 : q110.regs.get? .x16 = some (adjusted - old) := by
    simp only [q110, effect106, read_put_other _ .PC .x16 _ (by decide), read_put]

  let q110Both := if ¬ old.toNat < adjusted.toNat then q110Taken else q110
  have frameEnd : ProtectedFrame c.footprint c.p.entry q110Both := by
    by_cases h : ¬ old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,if_false]
    · exact frTaken
    · exact fr110
  have pcEnd : q110Both.regs.get? .PC = some (relativeAddress c.p.base 110) := by
    by_cases h : ¬ old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,if_false,pcTaken,pc110]
  have mainReg : q110Both.regs.get? .x16 = some (delta) := by
    by_cases h : ¬ old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,if_false]
    · have oldVal : q110Taken.regs.get? .x16 = some (signed) := by
        simpa only [q110Taken,effect102,staged102,read_put_other _ .PC .x16 _ (by decide),
          read_put_other _ .nextPC .x16 _ (by decide)] using known102_16
      rw [oldVal]
      simp [delta, difference, signed, h]
    · rw [known110_16]
      have hh : old.toNat < adjusted.toNat := Classical.byContradiction h
      simp [delta, difference, signed, hh]
  have memEnd : q110Both.mem = s.mem := by
    by_cases h : ¬ old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,if_false,
      q110Taken,effect102,q110,effect106,staged106,q106,staged102,q102,effect98,staged98,q98,effect96,staged96,q96,putMem]
  have keepEnd (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (h15 : reg ≠ .x15) (h16 : reg ≠ .x16) : q110Both.regs.get? reg = s.regs.get? reg := by
    by_cases h : ¬ old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,if_false,q110Taken,effect102,q110,effect106,staged106,q106,staged102,q102,effect98,staged98,q98,effect96,staged96,q96,
      read_put_other _ .PC reg _ hp,read_put_other _ .nextPC reg _ hn,read_put_other _ .x15 reg _ h15,read_put_other _ .x16 reg _ h16]
  have trace : Fetched c.p.base s ([readEvent c 96 (c.p.conn + smoothedOffset), pureEvent c 98] ++ [pureEvent c 102] ++
      (if ¬ old.toNat < adjusted.toNat then [] else [pureEvent c 106])) q110Both := by
    by_cases h : ¬ old.toNat < adjusted.toNat
    · simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_true,List.append_nil]
      have f : Fetched c.p.base q102 [pureEvent c 102] q110Taken := by
        simpa only [h,if_true] using branch
      have combined := pushTrace pre f
      exact combined
    · simp only [q110Both,h,not_false_eq_true,not_true_eq_false,if_false,List.append_assoc]
      have f : Fetched c.p.base q102 [pureEvent c 102] q106 := by
        simpa only [h,if_false] using branch
      exact pushTrace pre (pushTrace f trace106)

  have oldEnd : q110Both.regs.get? .x15 = some old := by
    have regTaken : q110Taken.regs.get? .x15 = some old := by
      simpa only [q110Taken,effect102,staged102,read_put_other _ .PC .x15 _ (by decide),
        read_put_other _ .nextPC .x15 _ (by decide)] using known102_15
    by_cases h : old.toNat < adjusted.toNat <;> simp only [q110Both,h,not_true_eq_false,
      not_false_eq_true,if_true,if_false,regTaken,known110_15]
  have keptstaged96 : RetainsRegs s staged96 := (RetainsRegs.refl s).set .nextPC (relativeAddress c.p.base 96 + 2#64)
  have kepteffect96 : RetainsRegs s effect96 := keptstaged96.set .x15 (old)
  have keptq98 : RetainsRegs s q98 := kepteffect96.set .PC (relativeAddress c.p.base 98)
  have keptstaged98 : RetainsRegs s staged98 := keptq98.set .nextPC (relativeAddress c.p.base 98 + 4#64)
  have kepteffect98 : RetainsRegs s effect98 := keptstaged98.set .x16 (signed)
  have keptq102 : RetainsRegs s q102 := kepteffect98.set .PC (relativeAddress c.p.base 102)
  have keptstaged102 : RetainsRegs s staged102 := keptq102.set .nextPC (relativeAddress c.p.base 102 + 4#64)
  have kepteffect102 : RetainsRegs s effect102 := keptstaged102.set .nextPC (relativeAddress c.p.base 110)
  have keptq110Taken : RetainsRegs s q110Taken := kepteffect102.set .PC (relativeAddress c.p.base 110)
  have keptq106 : RetainsRegs s q106 := keptstaged102.set .PC (relativeAddress c.p.base 106)
  have keptstaged106 : RetainsRegs s staged106 := keptq106.set .nextPC (relativeAddress c.p.base 106 + 4#64)
  have kepteffect106 : RetainsRegs s effect106 := keptstaged106.set .x16 (adjusted - old)
  have keptq110 : RetainsRegs s q110 := kepteffect106.set .PC (relativeAddress c.p.base 110)
  have keptq110Both : RetainsRegs s q110Both := retainsChoice keptq110Taken keptq110
  refine ⟨q110Both, keptq110Both, ?_,frameEnd,pcEnd,oldEnd,mainReg,memEnd,keepEnd⟩
  by_cases h : old.toNat < adjusted.toNat <;>
    simpa only [old,h,not_true_eq_false,not_false_eq_true,if_true,if_false,List.append_assoc] using trace

private theorem repeatsKeeping (c : Context) (later : (before c).first ≠ unset) :
    ∃ t, RetainsRegs c.p.entry t ∧ Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 55 := by
  let sample := latest c
  let low := minWord sample (before c).minimum
  let capped := cappedDelay (confirmedHandshake c) (delay c) (cap c)
  let adjusted := adjustedSample sample low capped
  let old := (before c).smoothed
  let delta := difference old adjusted
  let variance := weighted 2 3 (before c).variance delta
  let smooth := weighted 3 7 old adjusted
  let m44 := patchWord c.p.entry (c.physical latestOffset) sample
  let m58 := patchWord m44 (c.physical minimumOffset) low
  let m148 := patchWord m58 (c.physical varianceOffset) variance
  let m178 := patchWord m148 (c.physical smoothedOffset) smooth
  obtain ⟨q44, regs1, trace1, frame1, pc1, conn1, sample1, delay1, base1, mem1, keep1⟩ := repeatedStart c later
  obtain ⟨q58, regs2, trace2, frame2, pc2, low2, mem2, keep2⟩ :=
    repeatedMinimum c q44 frame1 pc1 sample1 base1 (unchangedOfMem mem1
      (unchangedAfterStore c (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (by decide) (fun _ _ => rfl)))
  have conn2 : q58.regs.get? .x10 = some c.p.conn :=
    (keep2 .x10 (by decide) (by decide) (by decide)).trans conn1
  have delay2 : q58.regs.get? .x12 = some c.p.delayPtr :=
    (keep2 .x12 (by decide) (by decide) (by decide)).trans delay1
  obtain ⟨q86, regs3, trace3, frame3, pc3, capped3, mem3, keep3⟩ := repeatedCap c q58 frame2 pc2 conn2 delay2
  have low3 : q86.regs.get? .x5 = some low :=
    (keep3 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans low2
  have sample3 : q86.regs.get? .x11 = some sample :=
    (keep3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep2 .x11 (by decide) (by decide) (by decide)).trans sample1)
  have mem58 : q58.mem = m58.mem := mem2.trans (patchMemCongr _ _ mem1)
  have unchangedAfterMinimum (off : Address) (field : WriteOffset off)
      (apartMinimum : off ≠ minimumOffset) (apartLatest : off ≠ latestOffset) :
      WordUnchanged c.p.entry m58 (c.physical off) :=
    unchangedAfterStore c field (Or.inr (Or.inr (Or.inl rfl))) apartMinimum
      (unchangedAfterStore c field (Or.inl rfl) apartLatest (fun _ _ => rfl))
  obtain ⟨q96, regs4, trace4, frame4, pc4, adjusted4, mem4, keep4⟩ :=
    repeatedDelayAdjust c q86 low capped frame3 pc3 low3 capped3 sample3
  have base4 : q96.regs.get? .x14 = some (c.p.conn + latestOffset) :=
    (keep4 .x14 (by decide) (by decide) (by decide) (by decide)).trans
      ((keep3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep2 .x14 (by decide) (by decide) (by decide)).trans base1))
  obtain ⟨q110, regs5, trace5, frame5, pc5, old5, delta5, mem5, keep5⟩ :=
    repeatedDifference c q96 adjusted frame4 pc4 base4 adjusted4 (unchangedOfMem
      (mem4.trans (mem3.trans mem58))
      (unchangedAfterMinimum smoothedOffset (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide) (by decide)))
  have base5 : q110.regs.get? .x14 = some (c.p.conn + latestOffset) :=
    (keep5 .x14 (by decide) (by decide) (by decide) (by decide)).trans base4
  have adjusted5 : q110.regs.get? .x11 = some adjusted :=
    (keep5 .x11 (by decide) (by decide) (by decide) (by decide)).trans adjusted4
  have ra5 : q110.regs.get? .x1 = some c.p.target :=
    (frame5.1 .x1 (by simp [ScratchRegister])).symm.trans c.ra
  obtain ⟨t, regs6, trace6, mem6, pc6, status6, keep6⟩ :=
    repeatedWeights c q110 adjusted delta frame5 pc5 base5 ra5 adjusted5 old5 delta5 (unchangedOfMem
      (mem5.trans (mem4.trans (mem3.trans mem58)))
      (unchangedAfterMinimum varianceOffset (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide) (by decide)))
  refine ⟨t,fun r h => regs6 r (regs5 r (regs4 r (regs3 r (regs2 r (regs1 r h))))),
    ?_, ?_, ⟨pc6, status6, ?_⟩, ?_⟩
  · simpa only [expectedTrace, later, if_neg, if_false, readEvent, pureEvent, writeEvent, List.append_assoc] using
      pushTrace trace1 (pushTrace trace2 (pushTrace trace3 (pushTrace trace4 (pushTrace trace5 trace6))))
  · have same : q110.mem = m58.mem := mem5.trans (mem4.trans (mem3.trans
      (mem2.trans (patchMemCongr _ _ mem1))))
    have out : t.mem = m178.mem := mem6.trans
      (patchMemCongr _ _ (patchMemCongr _ _ same))
    rw [out, referenceMemory, Quic.RTTSample.laterEstimate _ _ _ _ _ _ later]
    have addrOff (off : Word) : c.p.conn + off - c.p.conn = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [writeEstimate, later, decide_false, if_false, addrOff]
    rfl
  · intro reg hp hn h10 h11 h12 h13 h14 h5 h6 h15 h16 h17
    exact (keep6 reg hp hn h5 h6 h10 h11 h15 h16 h17).trans
      ((keep5 reg hp hn h15 h16).trans ((keep4 reg hp hn h6 h11).trans
      ((keep3 reg hp hn h6 h12 h13).trans ((keep2 reg hp hn h5).trans
      (keep1 reg hp hn h5 h6 h11 h14)))))
  · unfold expectedTrace
    dsimp only
    rw [if_neg later]
    split <;> split <;> split <;> split <;> try split
    all_goals simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega

theorem contractKeeping (c : Context) :
    ∃ t, RetainsRegs c.p.entry t ∧ Fetched c.p.base c.p.entry (expectedTrace c) t ∧
      t.mem = referenceMemory c ∧ NormalReturn c t ∧ (expectedTrace c).length ≤ 55 := by
  by_cases h : (before c).first = unset
  · exact initializesKeeping c h
  · exact repeatsKeeping c h

theorem initializes (c : Context) (init : (before c).first = unset) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 55 := by
  obtain ⟨t,_,rest⟩ := initializesKeeping c init
  exact ⟨t,rest⟩

theorem repeats (c : Context) (later : (before c).first ≠ unset) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
      NormalReturn c t ∧ (expectedTrace c).length ≤ 55 := by
  obtain ⟨t,_,rest⟩ := repeatsKeeping c later
  exact ⟨t,rest⟩

theorem contract : Contract := by
  intro c
  by_cases h : (before c).first = unset
  · exact initializes c h
  · exact repeats c h

theorem equal : Expected := by
  constructor <;> exact contract

theorem mutates_latest : LatestMutation := by
  intro c i hi changed
  obtain ⟨t, path, memory, returned, _⟩ := contract c
  refine ⟨t, path, returned, fun unchanged => changed ?_⟩
  have equal := (unchanged i hi).symm
  rw [memory] at equal
  have addrOff (off : Word) : c.p.conn + off - c.p.conn = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have storeOther (s : RAMMachine) (off value : Word)
      (writes : WriteOffset off) (distinct : latestOffset ≠ off) :
      (patchWord s (c.physical off) value).mem[(c.physical latestOffset + BitVec.ofNat 64 i).toNat]? =
        s.mem[(c.physical latestOffset + BitVec.ofNat 64 i).toNat]? :=
    patchWord_outside _ _ _ _ (outsideWord c (Or.inl rfl) writes distinct hi)
  have first := fun s value => storeOther s firstOffset value (Or.inr (Or.inl rfl)) (by decide)
  have minimum := fun s value => storeOther s minimumOffset value (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  have smoothed := fun s value => storeOther s smoothedOffset value (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
  have variance := fun s value => storeOther s varianceOffset value (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
  by_cases init : (before c).first = unset
  · rw [referenceMemory, firstEstimate _ _ _ _ _ _ init] at equal
    simpa only [writeEstimate, init, decide_true, if_true, addrOff, first, minimum, smoothed, variance,
      patchWord_byte _ _ _ _ hi] using equal
  · rw [referenceMemory, laterEstimate _ _ _ _ _ _ init] at equal
    simpa only [writeEstimate, init, decide_false, Bool.false_eq_true, if_false, addrOff, minimum, smoothed, variance,
      patchWord_byte _ _ _ _ hi] using equal

#print axioms initializes
#print axioms contractKeeping
#print axioms equal
#print axioms mutates_latest

end Quic.RTTSample.RISCV64
