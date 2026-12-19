import Proofs.QuicFrameStreamRISCV64Decode

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameStream.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-8)
  | 2 => .C_SDSP (0, r 1)
  | 4 => .C_SDSP (1, r 8)
  | 6 => .C_SDSP (2, r 9)
  | 8 => .C_SDSP (3, r 18)
  | 10 => .C_SDSP (4, r 19)
  | 12 => .C_SDSP (5, r 20)
  | 14 => .C_SDSP (6, r 21)
  | 16 => .C_SDSP (7, r 22)
  | 18 => .C_SDSP (8, r 23)
  | 20 => .C_SDSP (9, r 24)
  | 22 => .C_MV (r 9, r 10)
  | 24 => .C_MV (r 18, r 12)
  | 26 => .C_MV (r 19, r 13)
  | 28 => .LOAD (0, r 11, r 7, false, 8)
  | 32 => .LOAD (8, r 11, r 5, false, 8)
  | 36 => .LOAD (24, r 11, r 20, false, 8)
  | 40 => .C_LD (2, cr 3, cr 3)
  | 42 => .C_SDSP (10, r 7)
  | 44 => .C_MV (r 10, r 18)
  | 46 => .C_ADDI4SPN (cr 4, 22)
  | 48 => .C_LI (8, r 6)
  | 50 => .C_LI (0, r 15)
  | 52 => .RTYPE (r 6, r 20, r 7, .AND)
  | 56 => .BTYPE (64, r 0, r 7, .BEQ)
  | 60 => .BTYPE (136, r 11, r 5, .BGEU)
  | 64 => .RTYPE (r 5, r 10, r 17, .ADD)
  | 68 => .LOAD (0, r 17, r 13, true, 1)
  | 72 => .SHIFTIOP (6, r 13, r 14, .SRLI)
  | 76 => .C_LI (1, r 16)
  | 78 => .RTYPE (r 14, r 16, r 14, .SLL)
  | 82 => .RTYPE (r 5, r 11, r 15, .SUB)
  | 86 => .BTYPE (110, r 14, r 15, .BLTU)
  | 90 => .C_ADD (r 14, r 5)
  | 92 => .ITYPE (63, r 13, r 15, .ANDI)
  | 96 => .C_ADDI (1, r 5)
  | 98 => .BTYPE (22, r 14, r 5, .BGEU)
  | 102 => .RTYPE (r 5, r 10, r 17, .ADD)
  | 106 => .LOAD (0, r 17, r 17, true, 1)
  | 110 => .C_SLLI (8, r 15)
  | 112 => .RTYPE (r 17, r 15, r 15, .OR)
  | 116 => .C_ADDI (1, r 5)
  | 118 => .C_J (-10)
  | 120 => .C_SD (0, cr 4, cr 7)
  | 122 => .C_ADDI (8, r 12)
  | 124 => .SHIFTIOP (1, r 6, r 6, .SRLI)
  | 128 => .C_LI (1, r 7)
  | 130 => .BTYPE ((-80), r 7, r 6, .BNE)
  | 134 => .RTYPE (r 5, r 11, r 7, .SUB)
  | 138 => .C_LDSP (13, r 28)
  | 140 => .BTYPE (56, r 28, r 7, .BLTU)
  | 144 => .ITYPE (2, r 20, r 29, .ANDI)
  | 148 => .BTYPE (6, r 0, r 29, .BNE)
  | 152 => .C_MV (r 28, r 7)
  | 154 => .C_SDSP (13, r 28)
  | 156 => .RTYPE (r 28, r 5, r 21, .ADD)
  | 160 => .ITYPE (7, r 5, r 7, .ANDI)
  | 164 => .ITYPE (1, r 20, r 28, .ANDI)
  | 168 => .C_SDSP (14, r 7)
  | 170 => .C_SDSP (15, r 28)
  | 172 => .ITYPE (4088, r 5, r 5, .ANDI)
  | 176 => .C_MV (r 10, r 9)
  | 178 => .C_ADDI4SPN (cr 3, 20)
  | 180 => .RTYPE (r 5, r 18, r 12, .ADD)
  | 184 => .C_MV (r 13, r 19)
  | 186 => .JAL ((-9114), r 1)
  | 190 => .STORE (8, r 21, r 19, 8)
  | 194 => .C_J (2)
  | 196 => .C_LI (2, r 10)
  | 198 => .C_LDSP (0, r 1)
  | 200 => .C_LDSP (1, r 8)
  | 202 => .C_LDSP (2, r 9)
  | 204 => .C_LDSP (3, r 18)
  | 206 => .C_LDSP (4, r 19)
  | 208 => .C_LDSP (5, r 20)
  | 210 => .C_LDSP (6, r 21)
  | 212 => .C_LDSP (7, r 22)
  | 214 => .C_LDSP (8, r 23)
  | 216 => .C_LDSP (9, r 24)
  | 218 => .C_ADDI16SP (8)
  | 220 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_7119 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e006 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e422 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e826 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ec4a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f04e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f452 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f856 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fc5a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e0de s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e4e2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8932 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89b6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0185ba03 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_698c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e89e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_08b0 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4321 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4781 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_006a73b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04038063 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_08b2f463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005508b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0008c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0066d713 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4805 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e81733 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405587b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06e7e763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9716 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03f6f793 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e2fb63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005508b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0008c883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_07a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0117e7b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_b7f5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e21c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0621 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00135313 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4385 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fa7318e3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405583b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7e26 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03c3ec63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_002a7e93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e9363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8e1e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f4f2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01c28ab3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0072f393 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_001a7e13 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f89e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcf2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ff82f293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_088c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00590633 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_86ce s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c67fd0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0159b423 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4509 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6082 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6422 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_64c2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6962 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7982 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7a22 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7ac2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7b62 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6b86 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6c26 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6109 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.FrameStream.RISCV64
