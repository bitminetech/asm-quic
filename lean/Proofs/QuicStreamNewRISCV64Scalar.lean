import Proofs.QuicStreamNewRISCV64Decode

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.StreamNew.Registered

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
  | 22 => .C_SDSP (10, r 25)
  | 24 => .C_SDSP (11, r 26)
  | 26 => .C_SDSP (12, r 27)
  | 28 => .C_MV (r 25, r 10)
  | 30 => .C_MV (r 8, r 11)
  | 32 => .LOAD (928, r 25, r 5, false, 8)
  | 36 => .RTYPE (r 5, r 25, r 20, .ADD)
  | 40 => .C_MV (r 10, r 20)
  | 42 => .ITYPE (936, r 25, r 11, .ADDI)
  | 46 => .ITYPE (352, r 0, r 5, .ADDI)
  | 50 => .C_SDSP (14, r 5)
  | 52 => .C_ADDI4SPN (cr 4, 28)
  | 54 => .C_ADDI4SPN (cr 5, 30)
  | 56 => .JAL (-37864, r 1)
  | 60 => .C_BNEZ (70, cr 2)
  | 62 => .C_LD (0, cr 0, cr 1)
  | 64 => .C_ADD (r 9, r 25)
  | 66 => .C_LDSP (15, r 5)
  | 68 => .C_ADD (r 20, r 5)
  | 70 => .RTYPE (r 25, r 9, r 5, .SUB)
  | 74 => .C_SDSP (14, r 5)
  | 76 => .ITYPE (912, r 25, r 10, .ADDI)
  | 80 => .C_ADDI4SPN (cr 3, 28)
  | 82 => .C_ADDI4SPN (cr 4, 30)
  | 84 => .JAL (-37556, r 1)
  | 88 => .C_LDSP (15, r 10)
  | 90 => .STORE (8, r 10, r 20, 8)
  | 94 => .LOAD (0, r 9, r 5, true, 4)
  | 98 => .STORE (16, r 5, r 20, 8)
  | 102 => .C_LD (1, cr 0, cr 3)
  | 104 => .LOAD (16, r 8, r 6, false, 8)
  | 108 => .STORE (32, r 11, r 20, 8)
  | 112 => .STORE (40, r 6, r 20, 8)
  | 116 => .C_LI (2, r 5)
  | 118 => .C_ADDI (1, r 11)
  | 120 => .C_BNEZ (3, cr 3)
  | 122 => .ITYPE (1, r 5, r 5, .ORI)
  | 126 => .STORE (48, r 5, r 20, 8)
  | 130 => .C_LI (-1, r 5)
  | 132 => .STORE (328, r 5, r 20, 8)
  | 136 => .LOAD (128, r 25, r 5, false, 8)
  | 140 => .STORE (336, r 5, r 20, 8)
  | 144 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 148 => .LOAD (17, r 31, r 5, false, 8)
  | 152 => .C_BNEZ (3, cr 3)
  | 154 => .LOAD (25, r 31, r 5, false, 8)
  | 158 => .STORE (120, r 5, r 20, 8)
  | 162 => .LOAD (137, r 31, r 5, false, 8)
  | 166 => .STORE (24, r 5, r 20, 8)
  | 170 => .RTYPE (r 25, r 20, r 5, .SUB)
  | 174 => .C_SDSP (14, r 5)
  | 176 => .ITYPE (928, r 25, r 10, .ADDI)
  | 180 => .C_ADDI4SPN (cr 3, 28)
  | 182 => .C_ADDI4SPN (cr 4, 30)
  | 184 => .JAL (-37560, r 1)
  | 188 => .C_LDSP (15, r 10)
  | 190 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 194 => .STORE (137, r 10, r 31, 8)
  | 198 => .C_LI (0, r 10)
  | 200 => .C_LDSP (0, r 1)
  | 202 => .C_LDSP (1, r 8)
  | 204 => .C_LDSP (2, r 9)
  | 206 => .C_LDSP (3, r 18)
  | 208 => .C_LDSP (4, r 19)
  | 210 => .C_LDSP (5, r 20)
  | 212 => .C_LDSP (6, r 21)
  | 214 => .C_LDSP (7, r 22)
  | 216 => .C_LDSP (8, r 23)
  | 218 => .C_LDSP (9, r 24)
  | 220 => .C_LDSP (10, r 25)
  | 222 => .C_LDSP (11, r 26)
  | 224 => .C_LDSP (12, r 27)
  | 226 => .C_ADDI16SP (8)
  | 228 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_e8e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ecea s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f0ee s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8caa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_842e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0cb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005c8a33 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8552 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a8c8593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_16000293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b4 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c19f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e551 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6004 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_94e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_72e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9a16 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_419482b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_390c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d4df60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00aa3423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0004e283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005a3823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_640c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01043303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02ba3023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_026a3423 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4289 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e199 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0012e293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025a3823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_145a3423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_080cb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_145a3823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_011fb283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e199 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_019fb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_065a3c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_089fb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005a3c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_419a02b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d49f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_08afb4a3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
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
    exact decode_6cc6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6d66 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7d86 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6109 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.StreamNew.RISCV64
