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
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem alignedOffset (pointer : Address) (a : Nat) (p : pointer.toNat % 8 = 0)
    (off : a % 8 = 0) : (pointer + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, off]

private theorem readMapped (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : a = c.p.latestPtr ∨ a = c.p.delayPtr ∨ a = c.p.nowPtr ∨ a = c.p.conn + firstOffset ∨
      a = c.p.conn + minimumOffset ∨ a = c.p.conn + flagsOffset ∨ a = c.p.conn + delayOffset ∨
      a = c.p.conn + smoothedOffset ∨ a = c.p.conn + varianceOffset)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 (c.readScope a which) (c.readable a which)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked a which)
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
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
  have lease := c.wordPlatform.transport c.p.entry s _ _ frame (c.writable off which)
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
  frame_trans h (frame_patchWord _ _ _ _ (c.physicalSeparate off which))



theorem initializes (c : Context) (init : (before c).first = unset) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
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
      (by simp [latestOffset, firstOffset]) (c.latestExtent.1) sf0 rsrc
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
      (by simp [latestOffset, firstOffset]) (alignedOffset _ 2288 c.stateExtent.1 (by decide)) sf12 rsrc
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
      (by simp [latestOffset, firstOffset]) (c.nowExtent.1) sf22 rsrc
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
  refine ⟨q182, ?_, ?_, ?_, ?_⟩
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

#print axioms initializes

end Quic.RTTSample.RISCV64
