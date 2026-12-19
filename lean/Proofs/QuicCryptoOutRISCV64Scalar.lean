import Proofs.QuicCryptoOutRISCV64Decode

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.CryptoOut.Registered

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
  | 24 => .C_MV (r 20, r 11)
  | 26 => .LOAD (0, r 12, r 19, false, 8)
  | 30 => .C_ADD (r 19, r 9)
  | 32 => .LOAD (8, r 12, r 18, false, 8)
  | 36 => .C_ADD (r 18, r 9)
  | 38 => .LOAD (16, r 12, r 21, false, 8)
  | 42 => .C_LUI (1, r 5)
  | 44 => .C_ADDI (-16, r 5)
  | 46 => .BTYPE (148, r 21, r 5, .BLTU)
  | 50 => .C_LUI (2, r 5)
  | 52 => .ITYPE (3344, r 5, r 5, .ADDI)
  | 56 => .RTYPE (r 21, r 5, r 5, .SUB)
  | 60 => .LOAD (0, r 18, r 6, false, 8)
  | 64 => .BTYPE (130, r 6, r 5, .BLTU)
  | 68 => .LOAD (0, r 19, r 5, false, 8)
  | 72 => .BTYPE (40, r 0, r 5, .BNE)
  | 76 => .C_LUI (1, r 5)
  | 78 => .C_ADDI (-16, r 5)
  | 80 => .C_SDSP (14, r 5)
  | 82 => .C_MV (r 10, r 9)
  | 84 => .C_ADDI4SPN (cr 3, 28)
  | 86 => .C_ADDI4SPN (cr 4, 30)
  | 88 => .JAL (-18664, r 1)
  | 92 => .C_LDSP (15, r 5)
  | 94 => .BTYPE (96, r 0, r 5, .BEQ)
  | 98 => .STORE (0, r 5, r 19, 8)
  | 102 => .STORE (8, r 0, r 19, 8)
  | 106 => .STORE (16, r 0, r 19, 8)
  | 110 => .C_J (9)
  | 112 => .C_LUI (1, r 5)
  | 114 => .C_ADDI (-16, r 5)
  | 116 => .RTYPE (r 21, r 5, r 5, .SUB)
  | 120 => .LOAD (8, r 19, r 6, false, 8)
  | 124 => .BTYPE (70, r 6, r 5, .BLTU)
  | 128 => .C_SDSP (14, r 21)
  | 130 => .C_SDSP (15, r 0)
  | 132 => .C_MV (r 10, r 18)
  | 134 => .C_MV (r 11, r 20)
  | 136 => .C_ADDI4SPN (cr 4, 28)
  | 138 => .JAL (-1962, r 1)
  | 142 => .LOAD (0, r 19, r 5, false, 8)
  | 146 => .C_ADD (r 5, r 9)
  | 148 => .LOAD (8, r 19, r 6, false, 8)
  | 152 => .C_ADD (r 5, r 6)
  | 154 => .C_ADD (r 6, r 21)
  | 156 => .C_LI (0, r 7)
  | 158 => .BTYPE (24, r 21, r 7, .BEQ)
  | 162 => .RTYPE (r 7, r 20, r 28, .ADD)
  | 166 => .LOAD (0, r 28, r 29, true, 1)
  | 170 => .RTYPE (r 7, r 5, r 28, .ADD)
  | 174 => .STORE (0, r 29, r 28, 1)
  | 178 => .C_ADDI (1, r 7)
  | 180 => .C_J (-11)
  | 182 => .STORE (8, r 6, r 19, 8)
  | 186 => .C_LI (0, r 10)
  | 188 => .C_J (4)
  | 190 => .C_LI (2, r 10)
  | 192 => .C_J (2)
  | 194 => .C_LI (1, r 10)
  | 196 => .C_LDSP (0, r 1)
  | 198 => .C_LDSP (1, r 8)
  | 200 => .C_LDSP (2, r 9)
  | 202 => .C_LDSP (3, r 18)
  | 204 => .C_LDSP (4, r 19)
  | 206 => .C_LDSP (5, r 20)
  | 208 => .C_LDSP (6, r 21)
  | 210 => .C_LDSP (7, r 22)
  | 212 => .C_LDSP (8, r 23)
  | 214 => .C_LDSP (9, r 24)
  | 216 => .C_ADDI16SP (8)
  | 218 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_8a2e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00063983 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_99a6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00863903 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9926 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01063a83 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_12c1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0952ea63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6289 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d1028293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_415282b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00093303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0862e163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02029463 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_12c1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f18fb0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_72e6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06028063 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0059b023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a809 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_12c1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_415282b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0462e363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8d6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fc82 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85d2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_857ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92a6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_929a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9356 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4381 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01538c63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_007a0e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4e83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00728e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01de0023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0385 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_b7ed s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0069b423 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a021 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4509 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4505 s compressed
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

end Quic.CryptoOut.RISCV64
