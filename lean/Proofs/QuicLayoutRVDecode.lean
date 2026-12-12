import Proofs.QuicLayoutRVShort

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Put24.Contract

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

abbrev cr : BitVec 3 → cregidx := .Cregidx

def mulLow : mul_op := ⟨.Low, .Signed, .Signed⟩

inductive Encoding
  | full (word : BitVec 32)
  | compressed (word : BitVec 16)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .full _ => 4
  | .compressed _ => 2

def Encoding.decode : Encoding → SailM instruction
  | .full word => encdec_backwards word
  | .compressed word => encdec_compressed_backwards word

def Encoding.matches (e : Encoding) (i : Nat) : Prop :=
  match e with
  | .full word => isRVC (imageHalf i) = false ∧ BitVec.append (imageHalf (i+2)) (imageHalf i) = word
  | .compressed word => isRVC (imageHalf i) = true ∧ imageHalf i = word

instance (e : Encoding) (i : Nat) : Decidable (e.matches i) := by
  cases e <;> unfold Encoding.matches <;> infer_instance

structure InstructionSite where
  offset : Nat
  encoding : Encoding
  instruction : instruction

def instructionSites : List InstructionSite := [
  ⟨0, .full 0x0085b283, .LOAD (8, r 11, r 5, false, 8)⟩,
  ⟨4, .full 0x02000313, .ITYPE (32, r 0, r 6, .ADDI)⟩,
  ⟨8, .full 0x1062eb63, .BTYPE (278, r 6, r 5, .BLTU)⟩,
  ⟨12, .full 0x0005b283, .LOAD (0, r 11, r 5, false, 8)⟩,
  ⟨16, .full 0x0c000313, .ITYPE (192, r 0, r 6, .ADDI)⟩,
  ⟨20, .full 0x1062e763, .BTYPE (270, r 6, r 5, .BLTU)⟩,
  ⟨24, .full 0x00053283, .LOAD (0, r 10, r 5, false, 8)⟩,
  ⟨28, .full 0x0c000313, .ITYPE (192, r 0, r 6, .ADDI)⟩,
  ⟨32, .full 0x1062e163, .BTYPE (258, r 6, r 5, .BLTU)⟩,
  ⟨36, .full 0x00853283, .LOAD (8, r 10, r 5, false, 8)⟩,
  ⟨40, .compressed 0x4305, .C_LI (1, r 6)⟩,
  ⟨42, .full 0x0e629c63, .BTYPE (248, r 6, r 5, .BNE)⟩,
  ⟨46, .full 0x01053283, .LOAD (16, r 10, r 5, false, 8)⟩,
  ⟨50, .compressed 0x4305, .C_LI (1, r 6)⟩,
  ⟨52, .full 0x00628563, .BTYPE (10, r 6, r 5, .BEQ)⟩,
  ⟨56, .compressed 0x4309, .C_LI (2, r 6)⟩,
  ⟨58, .full 0x0e629463, .BTYPE (232, r 6, r 5, .BNE)⟩,
  ⟨62, .full 0x03853283, .LOAD (56, r 10, r 5, false, 8)⟩,
  ⟨66, .full 0x0e028063, .BTYPE (224, r 0, r 5, .BEQ)⟩,
  ⟨70, .compressed 0x68c1, .C_LUI (16, r 17)⟩,
  ⟨72, .full 0x0d12fd63, .BTYPE (218, r 17, r 5, .BGEU)⟩,
  ⟨76, .full 0x04053303, .LOAD (64, r 10, r 6, false, 8)⟩,
  ⟨80, .full 0x0c030963, .BTYPE (210, r 0, r 6, .BEQ)⟩,
  ⟨84, .full 0x001008b7, .UTYPE (256, r 17, .LUI)⟩,
  ⟨88, .full 0x0c68e563, .BTYPE (202, r 6, r 17, .BLTU)⟩,
  ⟨92, .full 0x04853383, .LOAD (72, r 10, r 7, false, 8)⟩,
  ⟨96, .compressed 0x68c1, .C_LUI (16, r 17)⟩,
  ⟨98, .full 0x0d13e063, .BTYPE (192, r 17, r 7, .BLTU)⟩,
  ⟨102, .compressed 0x4885, .C_LI (1, r 17)⟩,
  ⟨104, .compressed 0x18a2, .C_SLLI (40, r 17)⟩,
  ⟨106, .full 0x0a78ec63, .BTYPE (184, r 7, r 17, .BLTU)⟩,
  ⟨110, .full 0xfff38813, .ITYPE ((-1), r 7, r 16, .ADDI)⟩,
  ⟨114, .full 0x0103f833, .RTYPE (r 16, r 7, r 16, .AND)⟩,
  ⟨118, .full 0x0a081663, .BTYPE (172, r 0, r 16, .BNE)⟩,
  ⟨122, .full 0x05053803, .LOAD (80, r 10, r 16, false, 8)⟩,
  ⟨126, .compressed 0x4885, .C_LI (1, r 17)⟩,
  ⟨128, .compressed 0x18a2, .C_SLLI (40, r 17)⟩,
  ⟨130, .full 0x0b187063, .BTYPE (160, r 17, r 16, .BGEU)⟩,
  ⟨134, .full 0x05853803, .LOAD (88, r 10, r 16, false, 8)⟩,
  ⟨138, .full 0x08080c63, .BTYPE (152, r 0, r 16, .BEQ)⟩,
  ⟨142, .full 0x09187a63, .BTYPE (148, r 17, r 16, .BGEU)⟩,
  ⟨146, .full 0x06053803, .LOAD (96, r 10, r 16, false, 8)⟩,
  ⟨150, .full 0x09187663, .BTYPE (140, r 17, r 16, .BGEU)⟩,
  ⟨154, .compressed 0x4885, .C_LI (1, r 17)⟩,
  ⟨156, .compressed 0x18f2, .C_SLLI (60, r 17)⟩,
  ⟨158, .full 0x06853803, .LOAD (104, r 10, r 16, false, 8)⟩,
  ⟨162, .full 0x09187063, .BTYPE (128, r 17, r 16, .BGEU)⟩,
  ⟨166, .full 0x07053803, .LOAD (112, r 10, r 16, false, 8)⟩,
  ⟨170, .full 0x07187c63, .BTYPE (120, r 17, r 16, .BGEU)⟩,
  ⟨174, .full 0x07853803, .LOAD (120, r 10, r 16, false, 8)⟩,
  ⟨178, .full 0x07187863, .BTYPE (112, r 17, r 16, .BGEU)⟩,
  ⟨182, .full 0x08053803, .LOAD (128, r 10, r 16, false, 8)⟩,
  ⟨186, .full 0x06080463, .BTYPE (104, r 0, r 16, .BEQ)⟩,
  ⟨190, .full 0x08853803, .LOAD (136, r 10, r 16, false, 8)⟩,
  ⟨194, .compressed 0x4885, .C_LI (1, r 17)⟩,
  ⟨196, .full 0x0508ef63, .BTYPE (94, r 16, r 17, .BLTU)⟩,
  ⟨200, .full 0x0b853803, .LOAD (184, r 10, r 16, false, 8)⟩,
  ⟨204, .full 0x008008b7, .UTYPE (2048, r 17, .LUI)⟩,
  ⟨208, .full 0x05187963, .BTYPE (82, r 17, r 16, .BGEU)⟩,
  ⟨212, .full 0x09053803, .LOAD (144, r 10, r 16, false, 8)⟩,
  ⟨216, .compressed 0x48c1, .C_LI (16, r 17)⟩,
  ⟨218, .full 0x05186463, .BTYPE (72, r 17, r 16, .BLTU)⟩,
  ⟨222, .compressed 0x68c1, .C_LUI (16, r 17)⟩,
  ⟨224, .full 0x0508e163, .BTYPE (66, r 16, r 17, .BLTU)⟩,
  ⟨228, .compressed 0x86b2, .C_MV (r 13, r 12)⟩,
  ⟨230, .compressed 0x6885, .C_LUI (1, r 17)⟩,
  ⟨232, .full 0x9d888893, .ITYPE ((-1576), r 17, r 17, .ADDI)⟩,
  ⟨236, .full 0x031285b3, .MUL (r 17, r 5, r 11, mulLow)⟩,
  ⟨240, .full 0x5c800893, .ITYPE (1480, r 0, r 17, .ADDI)⟩,
  ⟨244, .compressed 0x95c6, .C_ADD (r 11, r 17)⟩,
  ⟨246, .full 0x16000893, .ITYPE (352, r 0, r 17, .ADDI)⟩,
  ⟨250, .full 0x03130633, .MUL (r 17, r 6, r 12, mulLow)⟩,
  ⟨254, .compressed 0x962e, .C_ADD (r 12, r 11)⟩,
  ⟨256, .full 0x03f60613, .ITYPE (63, r 12, r 12, .ADDI)⟩,
  ⟨260, .full 0xfc067613, .ITYPE ((-64), r 12, r 12, .ANDI)⟩,
  ⟨264, .full 0x00760533, .RTYPE (r 7, r 12, r 10, .ADD)⟩,
  ⟨268, .compressed 0xe288, .C_SD (0, cr 5, cr 2)⟩,
  ⟨270, .full 0x5c800893, .ITYPE (1480, r 0, r 17, .ADDI)⟩,
  ⟨274, .full 0x0116b423, .STORE (8, r 17, r 13, 8)⟩,
  ⟨278, .compressed 0xea8c, .C_SD (2, cr 5, cr 3)⟩,
  ⟨280, .compressed 0xee90, .C_SD (3, cr 5, cr 4)⟩,
  ⟨282, .compressed 0x4501, .C_LI (0, r 10)⟩,
  ⟨284, .compressed 0x8082, .C_JR (r 1)⟩,
  ⟨286, .compressed 0x4505, .C_LI (1, r 10)⟩,
  ⟨288, .compressed 0x8082, .C_JR (r 1)⟩,
  ⟨290, .compressed 0x4519, .C_LI (6, r 10)⟩,
  ⟨292, .compressed 0x8082, .C_JR (r 1)⟩
]

theorem instructionOffsets : instructionSites.map InstructionSite.offset = offsets := rfl


private theorem matchesImage :
    instructionSites.all (fun row => decide (row.encoding.matches row.offset)) = true := by
  decide +kernel

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem executableFeatures (s : RAMMachine)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
      (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  have mul : (currentlyEnabled .Ext_M).run s = .ok true s := by
    simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  refine ⟨mul, ?_⟩
  simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
  rw [show (hartSupports .Ext_Zmmul ||
    (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

private theorem decodedMulOp (s : RAMMachine) :
    (encdec_mul_op_backwards 0).run s = .ok mulLow s := rfl

private structure Features (s : RAMMachine) : Prop where
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  mul : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s

macro "decodeLayoutFull" : tactic => `(tactic|
  (unfold encdec_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pauseEnabled,
      (Features.noLanding (by assumption)), (Features.mul (by assumption)),
      (Features.zmmul (by assumption)), decodedMulOp, ↓reduceIte]
   rfl))

macro "decodeLayoutCompressed" : tactic => `(tactic|
  (unfold encdec_compressed_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decodeReg, (Features.compressed (by assumption)), ↓reduceIte]
   rfl))

private theorem decode0 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0085b283).run s = .ok (.LOAD (8, r 11, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode4 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x02000313).run s = .ok (.ITYPE (32, r 0, r 6, .ADDI)) s := by
  decodeLayoutFull

private theorem decode8 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x1062eb63).run s = .ok (.BTYPE (278, r 6, r 5, .BLTU)) s := by
  decodeLayoutFull

private theorem decode12 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0005b283).run s = .ok (.LOAD (0, r 11, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode16 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0c000313).run s = .ok (.ITYPE (192, r 0, r 6, .ADDI)) s := by
  decodeLayoutFull

private theorem decode20 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x1062e763).run s = .ok (.BTYPE (270, r 6, r 5, .BLTU)) s := by
  decodeLayoutFull

private theorem decode24 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x00053283).run s = .ok (.LOAD (0, r 10, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode28 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0c000313).run s = .ok (.ITYPE (192, r 0, r 6, .ADDI)) s := by
  decodeLayoutFull

private theorem decode32 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x1062e163).run s = .ok (.BTYPE (258, r 6, r 5, .BLTU)) s := by
  decodeLayoutFull

private theorem decode36 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x00853283).run s = .ok (.LOAD (8, r 10, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode40 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4305).run s = .ok (.C_LI (1, r 6)) s := by
  decodeLayoutCompressed

private theorem decode42 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0e629c63).run s = .ok (.BTYPE (248, r 6, r 5, .BNE)) s := by
  decodeLayoutFull

private theorem decode46 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x01053283).run s = .ok (.LOAD (16, r 10, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode50 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4305).run s = .ok (.C_LI (1, r 6)) s := by
  decodeLayoutCompressed

private theorem decode52 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x00628563).run s = .ok (.BTYPE (10, r 6, r 5, .BEQ)) s := by
  decodeLayoutFull

private theorem decode56 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4309).run s = .ok (.C_LI (2, r 6)) s := by
  decodeLayoutCompressed

private theorem decode58 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0e629463).run s = .ok (.BTYPE (232, r 6, r 5, .BNE)) s := by
  decodeLayoutFull

private theorem decode62 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x03853283).run s = .ok (.LOAD (56, r 10, r 5, false, 8)) s := by
  decodeLayoutFull

private theorem decode66 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0e028063).run s = .ok (.BTYPE (224, r 0, r 5, .BEQ)) s := by
  decodeLayoutFull

private theorem decode70 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x68c1).run s = .ok (.C_LUI (16, r 17)) s := by
  decodeLayoutCompressed

private theorem decode72 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0d12fd63).run s = .ok (.BTYPE (218, r 17, r 5, .BGEU)) s := by
  decodeLayoutFull

private theorem decode76 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x04053303).run s = .ok (.LOAD (64, r 10, r 6, false, 8)) s := by
  decodeLayoutFull

private theorem decode80 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0c030963).run s = .ok (.BTYPE (210, r 0, r 6, .BEQ)) s := by
  decodeLayoutFull

private theorem decode84 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x001008b7).run s = .ok (.UTYPE (256, r 17, .LUI)) s := by
  decodeLayoutFull

private theorem decode88 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0c68e563).run s = .ok (.BTYPE (202, r 6, r 17, .BLTU)) s := by
  decodeLayoutFull

private theorem decode92 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x04853383).run s = .ok (.LOAD (72, r 10, r 7, false, 8)) s := by
  decodeLayoutFull

private theorem decode96 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x68c1).run s = .ok (.C_LUI (16, r 17)) s := by
  decodeLayoutCompressed

private theorem decode98 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0d13e063).run s = .ok (.BTYPE (192, r 17, r 7, .BLTU)) s := by
  decodeLayoutFull

private theorem decode102 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4885).run s = .ok (.C_LI (1, r 17)) s := by
  decodeLayoutCompressed

private theorem decode104 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x18a2).run s = .ok (.C_SLLI (40, r 17)) s := by
  decodeLayoutCompressed

private theorem decode106 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0a78ec63).run s = .ok (.BTYPE (184, r 7, r 17, .BLTU)) s := by
  decodeLayoutFull

private theorem decode110 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0xfff38813).run s = .ok (.ITYPE ((-1), r 7, r 16, .ADDI)) s := by
  decodeLayoutFull

private theorem decode114 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0103f833).run s = .ok (.RTYPE (r 16, r 7, r 16, .AND)) s := by
  decodeLayoutFull

private theorem decode118 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0a081663).run s = .ok (.BTYPE (172, r 0, r 16, .BNE)) s := by
  decodeLayoutFull

private theorem decode122 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x05053803).run s = .ok (.LOAD (80, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode126 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4885).run s = .ok (.C_LI (1, r 17)) s := by
  decodeLayoutCompressed

private theorem decode128 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x18a2).run s = .ok (.C_SLLI (40, r 17)) s := by
  decodeLayoutCompressed

private theorem decode130 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0b187063).run s = .ok (.BTYPE (160, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode134 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x05853803).run s = .ok (.LOAD (88, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode138 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x08080c63).run s = .ok (.BTYPE (152, r 0, r 16, .BEQ)) s := by
  decodeLayoutFull

private theorem decode142 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x09187a63).run s = .ok (.BTYPE (148, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode146 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x06053803).run s = .ok (.LOAD (96, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode150 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x09187663).run s = .ok (.BTYPE (140, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode154 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4885).run s = .ok (.C_LI (1, r 17)) s := by
  decodeLayoutCompressed

private theorem decode156 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x18f2).run s = .ok (.C_SLLI (60, r 17)) s := by
  decodeLayoutCompressed

private theorem decode158 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x06853803).run s = .ok (.LOAD (104, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode162 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x09187063).run s = .ok (.BTYPE (128, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode166 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x07053803).run s = .ok (.LOAD (112, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode170 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x07187c63).run s = .ok (.BTYPE (120, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode174 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x07853803).run s = .ok (.LOAD (120, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode178 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x07187863).run s = .ok (.BTYPE (112, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode182 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x08053803).run s = .ok (.LOAD (128, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode186 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x06080463).run s = .ok (.BTYPE (104, r 0, r 16, .BEQ)) s := by
  decodeLayoutFull

private theorem decode190 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x08853803).run s = .ok (.LOAD (136, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode194 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4885).run s = .ok (.C_LI (1, r 17)) s := by
  decodeLayoutCompressed

private theorem decode196 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0508ef63).run s = .ok (.BTYPE (94, r 16, r 17, .BLTU)) s := by
  decodeLayoutFull

private theorem decode200 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0b853803).run s = .ok (.LOAD (184, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode204 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x008008b7).run s = .ok (.UTYPE (2048, r 17, .LUI)) s := by
  decodeLayoutFull

private theorem decode208 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x05187963).run s = .ok (.BTYPE (82, r 17, r 16, .BGEU)) s := by
  decodeLayoutFull

private theorem decode212 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x09053803).run s = .ok (.LOAD (144, r 10, r 16, false, 8)) s := by
  decodeLayoutFull

private theorem decode216 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x48c1).run s = .ok (.C_LI (16, r 17)) s := by
  decodeLayoutCompressed

private theorem decode218 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x05186463).run s = .ok (.BTYPE (72, r 17, r 16, .BLTU)) s := by
  decodeLayoutFull

private theorem decode222 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x68c1).run s = .ok (.C_LUI (16, r 17)) s := by
  decodeLayoutCompressed

private theorem decode224 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0508e163).run s = .ok (.BTYPE (66, r 16, r 17, .BLTU)) s := by
  decodeLayoutFull

private theorem decode228 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x86b2).run s = .ok (.C_MV (r 13, r 12)) s := by
  decodeLayoutCompressed

private theorem decode230 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x6885).run s = .ok (.C_LUI (1, r 17)) s := by
  decodeLayoutCompressed

private theorem decode232 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x9d888893).run s = .ok (.ITYPE ((-1576), r 17, r 17, .ADDI)) s := by
  decodeLayoutFull

private theorem decode236 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x031285b3).run s = .ok (.MUL (r 17, r 5, r 11, mulLow)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, features.noLanding, features.mul, features.zmmul,
    show Sail.BitVec.extractLsb (0x031285b3 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
    decodedMulOp, ↓reduceIte]
  rfl

private theorem decode240 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x5c800893).run s = .ok (.ITYPE (1480, r 0, r 17, .ADDI)) s := by
  decodeLayoutFull

private theorem decode244 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x95c6).run s = .ok (.C_ADD (r 11, r 17)) s := by
  decodeLayoutCompressed

private theorem decode246 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x16000893).run s = .ok (.ITYPE (352, r 0, r 17, .ADDI)) s := by
  decodeLayoutFull

private theorem decode250 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x03130633).run s = .ok (.MUL (r 17, r 6, r 12, mulLow)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, features.noLanding, features.mul, features.zmmul,
    show Sail.BitVec.extractLsb (0x03130633 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
    decodedMulOp, ↓reduceIte]
  rfl

private theorem decode254 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x962e).run s = .ok (.C_ADD (r 12, r 11)) s := by
  decodeLayoutCompressed

private theorem decode256 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x03f60613).run s = .ok (.ITYPE (63, r 12, r 12, .ADDI)) s := by
  decodeLayoutFull

private theorem decode260 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0xfc067613).run s = .ok (.ITYPE ((-64), r 12, r 12, .ANDI)) s := by
  decodeLayoutFull

private theorem decode264 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x00760533).run s = .ok (.RTYPE (r 7, r 12, r 10, .ADD)) s := by
  decodeLayoutFull

private theorem decode268 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0xe288).run s = .ok (.C_SD (0, cr 5, cr 2)) s := by
  decodeLayoutCompressed

private theorem decode270 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x5c800893).run s = .ok (.ITYPE (1480, r 0, r 17, .ADDI)) s := by
  decodeLayoutFull

private theorem decode274 (s : RAMMachine) (features : Features s) :
    (encdec_backwards 0x0116b423).run s = .ok (.STORE (8, r 17, r 13, 8)) s := by
  decodeLayoutFull

private theorem decode278 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0xea8c).run s = .ok (.C_SD (2, cr 5, cr 3)) s := by
  decodeLayoutCompressed

private theorem decode280 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0xee90).run s = .ok (.C_SD (3, cr 5, cr 4)) s := by
  decodeLayoutCompressed

private theorem decode282 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  decodeLayoutCompressed

private theorem decode284 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  decodeLayoutCompressed

private theorem decode286 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4505).run s = .ok (.C_LI (1, r 10)) s := by
  decodeLayoutCompressed

private theorem decode288 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  decodeLayoutCompressed

private theorem decode290 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x4519).run s = .ok (.C_LI (6, r 10)) s := by
  decodeLayoutCompressed

private theorem decode292 (s : RAMMachine) (features : Features s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  decodeLayoutCompressed

private theorem decodeSite (s : RAMMachine) (features : Features s)
    (row : InstructionSite) (listed : row ∈ instructionSites) :
    row.encoding.decode.run s = .ok row.instruction s := by
  simp only [instructionSites, List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decode0 s features
  · exact decode4 s features
  · exact decode8 s features
  · exact decode12 s features
  · exact decode16 s features
  · exact decode20 s features
  · exact decode24 s features
  · exact decode28 s features
  · exact decode32 s features
  · exact decode36 s features
  · exact decode40 s features
  · exact decode42 s features
  · exact decode46 s features
  · exact decode50 s features
  · exact decode52 s features
  · exact decode56 s features
  · exact decode58 s features
  · exact decode62 s features
  · exact decode66 s features
  · exact decode70 s features
  · exact decode72 s features
  · exact decode76 s features
  · exact decode80 s features
  · exact decode84 s features
  · exact decode88 s features
  · exact decode92 s features
  · exact decode96 s features
  · exact decode98 s features
  · exact decode102 s features
  · exact decode104 s features
  · exact decode106 s features
  · exact decode110 s features
  · exact decode114 s features
  · exact decode118 s features
  · exact decode122 s features
  · exact decode126 s features
  · exact decode128 s features
  · exact decode130 s features
  · exact decode134 s features
  · exact decode138 s features
  · exact decode142 s features
  · exact decode146 s features
  · exact decode150 s features
  · exact decode154 s features
  · exact decode156 s features
  · exact decode158 s features
  · exact decode162 s features
  · exact decode166 s features
  · exact decode170 s features
  · exact decode174 s features
  · exact decode178 s features
  · exact decode182 s features
  · exact decode186 s features
  · exact decode190 s features
  · exact decode194 s features
  · exact decode196 s features
  · exact decode200 s features
  · exact decode204 s features
  · exact decode208 s features
  · exact decode212 s features
  · exact decode216 s features
  · exact decode218 s features
  · exact decode222 s features
  · exact decode224 s features
  · exact decode228 s features
  · exact decode230 s features
  · exact decode232 s features
  · exact decode236 s features
  · exact decode240 s features
  · exact decode244 s features
  · exact decode246 s features
  · exact decode250 s features
  · exact decode254 s features
  · exact decode256 s features
  · exact decode260 s features
  · exact decode264 s features
  · exact decode268 s features
  · exact decode270 s features
  · exact decode274 s features
  · exact decode278 s features
  · exact decode280 s features
  · exact decode282 s features
  · exact decode284 s features
  · exact decode286 s features
  · exact decode288 s features
  · exact decode290 s features
  · exact decode292 s features

theorem fetchSite {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {row : InstructionSite} (listed : row ∈ instructionSites)
    (frame : ProtectedFrame entry.context.footprint entry.context.entry s)
    (pc : s.regs.get? .PC = some (entry.context.pc + BitVec.ofNat 64 row.offset)) :
    fetchInstruction.run s = .ok (some (row.encoding.width, row.instruction)) s := by
  have member : row.offset ∈ offsets := instructionOffsets ▸ List.mem_map.mpr ⟨row, listed, rfl⟩
  have fetched := fetch_at h row.offset member frame pc
  have misa : s.regs.get? .misa = some 0x800000000014112d#64 :=
    (frame.1 .misa (by simp [ScratchRegister])).symm.trans h.misa
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  have features : Features s := ⟨zca_of_frame frame h.misa,
    landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege, mul, zmmul⟩
  have decoded := decodeSite s features row listed
  have bytes := of_decide_eq_true (List.all_eq_true.mp matchesImage row listed)
  cases encoding : row.encoding with
  | full word =>
    simp only [encoding, Encoding.matches] at bytes
    obtain ⟨width, identity⟩ := bytes
    simp only [width, Bool.false_eq_true, if_false] at fetched
    change (fetch ()).run s = .ok (.F_Base
      (BitVec.append (imageHalf (row.offset+2)) (imageHalf row.offset))) s at fetched
    rw [identity] at fetched
    simp only [encoding, Encoding.decode] at decoded
    simp only [fetchInstruction, run_bind, fetched, Encoding.width, decoded, run_pure]
  | compressed word =>
    simp only [encoding, Encoding.matches] at bytes
    obtain ⟨width, identity⟩ := bytes
    simp only [width, if_true] at fetched
    rw [identity] at fetched
    simp only [encoding, Encoding.decode] at decoded
    simp only [fetchInstruction, run_bind, fetched, Encoding.width, decoded, run_pure]

end Quic.Layout.RISCV64
