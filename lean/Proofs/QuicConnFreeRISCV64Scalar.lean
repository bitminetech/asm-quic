import Proofs.QuicConnFreeRISCV64Decode

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.ConnFree.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-9)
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
  | 30 => .C_LD (0, cr 3, cr 1)
  | 32 => .C_ADD (r 9, r 25)
  | 34 => .LOAD (2032, r 9, r 10, false, 8)
  | 38 => .C_SDSP (16, r 10)
  | 40 => .C_ADDI4SPN (cr 3, 32)
  | 42 => .C_MV (r 10, r 25)
  | 44 => .JAL (-32476, r 1)
  | 48 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 52 => .LOAD (145, r 31, r 20, false, 8)
  | 56 => .BTYPE (48, r 0, r 20, .BEQ)
  | 60 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 64 => .LOAD (153, r 31, r 5, false, 8)
  | 68 => .C_SLLI (7, r 5)
  | 70 => .RTYPE (r 20, r 25, r 6, .ADD)
  | 74 => .C_ADD (r 6, r 5)
  | 76 => .LOAD (0, r 6, r 10, false, 8)
  | 80 => .C_BEQZ (6, cr 2)
  | 82 => .C_SDSP (16, r 10)
  | 84 => .C_ADDI4SPN (cr 3, 32)
  | 86 => .C_MV (r 10, r 25)
  | 88 => .JAL (-32520, r 1)
  | 92 => .C_MV (r 10, r 20)
  | 94 => .C_SDSP (16, r 10)
  | 96 => .C_ADDI4SPN (cr 3, 32)
  | 98 => .C_MV (r 10, r 25)
  | 100 => .JAL (-32532, r 1)
  | 104 => .LOAD (328, r 9, r 10, false, 8)
  | 108 => .C_SDSP (16, r 10)
  | 110 => .C_ADDI4SPN (cr 3, 32)
  | 112 => .C_MV (r 10, r 25)
  | 114 => .JAL (-32546, r 1)
  | 118 => .ITYPE (344, r 9, r 18, .ADDI)
  | 122 => .C_LI (3, r 19)
  | 124 => .LOAD (368, r 18, r 10, false, 8)
  | 128 => .C_SDSP (16, r 10)
  | 130 => .C_ADDI4SPN (cr 3, 32)
  | 132 => .C_MV (r 10, r 25)
  | 134 => .JAL (-32566, r 1)
  | 138 => .LOAD (392, r 18, r 10, false, 8)
  | 142 => .C_SDSP (16, r 10)
  | 144 => .C_ADDI4SPN (cr 3, 32)
  | 146 => .C_MV (r 10, r 25)
  | 148 => .JAL (-32580, r 1)
  | 152 => .STORE (368, r 0, r 18, 8)
  | 156 => .STORE (392, r 0, r 18, 8)
  | 160 => .ITYPE (496, r 18, r 18, .ADDI)
  | 164 => .C_ADDI (-1, r 19)
  | 166 => .BTYPE (-42, r 0, r 19, .BNE)
  | 170 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 174 => .LOAD (137, r 31, r 18, false, 8)
  | 178 => .C_LI (-1, r 5)
  | 180 => .BTYPE (36, r 5, r 18, .BEQ)
  | 184 => .C_SDSP (14, r 18)
  | 186 => .ITYPE (928, r 25, r 10, .ADDI)
  | 190 => .C_ADDI4SPN (cr 3, 28)
  | 192 => .C_ADDI4SPN (cr 4, 30)
  | 194 => .JAL (-31266, r 1)
  | 198 => .C_LDSP (15, r 10)
  | 200 => .C_ADD (r 10, r 25)
  | 202 => .LOAD (24, r 10, r 18, false, 8)
  | 206 => .C_ADDI4SPN (cr 3, 30)
  | 208 => .C_MV (r 10, r 25)
  | 210 => .JAL (6366, r 1)
  | 214 => .C_J (-18)
  | 216 => .STORE (2032, r 0, r 9, 8)
  | 220 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 224 => .STORE (145, r 0, r 31, 8)
  | 228 => .STORE (328, r 0, r 9, 8)
  | 232 => .STORE (4, r 0, r 9, 4)
  | 236 => .C_LI (0, r 10)
  | 238 => .C_LDSP (0, r 1)
  | 240 => .C_LDSP (1, r 8)
  | 242 => .C_LDSP (2, r 9)
  | 244 => .C_LDSP (3, r 18)
  | 246 => .C_LDSP (4, r 19)
  | 248 => .C_LDSP (5, r 20)
  | 250 => .C_LDSP (6, r 21)
  | 252 => .C_LDSP (7, r 22)
  | 254 => .C_LDSP (8, r 23)
  | 256 => .C_LDSP (9, r 24)
  | 258 => .C_LDSP (10, r 25)
  | 260 => .C_LDSP (11, r 26)
  | 262 => .C_LDSP (12, r 27)
  | 264 => .C_ADDI16SP (9)
  | 266 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_7175 s compressed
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
    exact decode_6184 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_94e6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7f04b503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_924f80ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_091fba03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_020a0863 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_099fb283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_029e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_014c8333 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9316 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00033503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c511 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8f8f80ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8552 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8ecf80ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1484b503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8def80ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_15848913 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_498d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_17093503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8caf80ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_18893503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8bcf80ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_16093823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_18093423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1f090913 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_19fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fc099be3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_089fb903 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02590263 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ddef80ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01853903 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0df010ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_bff1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7e04b823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_080fb8a3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1404b423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0004a223 s landing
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
    exact decode_6149 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.ConnFree.RISCV64
