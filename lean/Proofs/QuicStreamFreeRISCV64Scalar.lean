import Proofs.QuicStreamFreeRISCV64Decode

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.StreamFree.Registered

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
  | 30 => .C_LD (0, cr 3, cr 3)
  | 32 => .C_ADD (r 11, r 25)
  | 34 => .C_MV (r 18, r 11)
  | 36 => .C_ADDI (8, r 11)
  | 38 => .ITYPE (912, r 25, r 10, .ADDI)
  | 42 => .C_ADDI4SPN (cr 4, 30)
  | 44 => .JAL (-37724, r 1)
  | 48 => .C_LDSP (15, r 10)
  | 50 => .C_ADD (r 10, r 25)
  | 52 => .C_MV (r 19, r 10)
  | 54 => .LOAD (72, r 18, r 10, false, 8)
  | 58 => .C_BEQZ (13, cr 2)
  | 60 => .RTYPE (r 10, r 25, r 5, .ADD)
  | 64 => .LOAD (0, r 5, r 5, false, 8)
  | 68 => .STORE (72, r 5, r 18, 8)
  | 72 => .C_SDSP (16, r 10)
  | 74 => .C_ADDI4SPN (cr 3, 32)
  | 76 => .C_MV (r 10, r 25)
  | 78 => .JAL (-39086, r 1)
  | 82 => .C_J (-14)
  | 84 => .LOAD (304, r 18, r 10, false, 8)
  | 88 => .C_BEQZ (13, cr 2)
  | 90 => .RTYPE (r 10, r 25, r 5, .ADD)
  | 94 => .LOAD (0, r 5, r 5, false, 8)
  | 98 => .STORE (304, r 5, r 18, 8)
  | 102 => .C_SDSP (16, r 10)
  | 104 => .C_ADDI4SPN (cr 3, 32)
  | 106 => .C_MV (r 10, r 25)
  | 108 => .JAL (-39116, r 1)
  | 112 => .C_J (-14)
  | 114 => .RTYPE (r 25, r 18, r 5, .SUB)
  | 118 => .C_SDSP (14, r 5)
  | 120 => .ITYPE (928, r 25, r 10, .ADDI)
  | 124 => .C_ADDI4SPN (cr 3, 28)
  | 126 => .C_ADDI4SPN (cr 4, 30)
  | 128 => .JAL (-37744, r 1)
  | 132 => .C_LDSP (15, r 20)
  | 134 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 138 => .LOAD (137, r 31, r 5, false, 8)
  | 142 => .BTYPE (18, r 20, r 5, .BNE)
  | 146 => .LOAD (24, r 18, r 6, false, 8)
  | 150 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 154 => .STORE (137, r 6, r 31, 8)
  | 158 => .C_J (22)
  | 160 => .C_LI (-1, r 6)
  | 162 => .BTYPE (40, r 6, r 5, .BEQ)
  | 166 => .C_MV (r 10, r 5)
  | 168 => .C_SDSP (14, r 10)
  | 170 => .ITYPE (928, r 25, r 10, .ADDI)
  | 174 => .C_ADDI4SPN (cr 3, 28)
  | 176 => .C_ADDI4SPN (cr 4, 30)
  | 178 => .JAL (-37826, r 1)
  | 182 => .C_LDSP (15, r 10)
  | 184 => .C_ADD (r 10, r 25)
  | 186 => .LOAD (24, r 10, r 5, false, 8)
  | 190 => .BTYPE (-30, r 20, r 5, .BNE)
  | 194 => .LOAD (24, r 18, r 6, false, 8)
  | 198 => .STORE (24, r 6, r 10, 8)
  | 202 => .STORE (4, r 0, r 18, 4)
  | 206 => .C_LI (0, r 10)
  | 208 => .C_LDSP (0, r 1)
  | 210 => .C_LDSP (1, r 8)
  | 212 => .C_LDSP (2, r 9)
  | 214 => .C_LDSP (3, r 18)
  | 216 => .C_LDSP (4, r 19)
  | 218 => .C_LDSP (5, r 20)
  | 220 => .C_LDSP (6, r 21)
  | 222 => .C_LDSP (7, r 22)
  | 224 => .C_LDSP (8, r 23)
  | 226 => .C_LDSP (9, r 24)
  | 228 => .C_LDSP (10, r 25)
  | 230 => .C_LDSP (11, r 26)
  | 232 => .C_LDSP (12, r 27)
  | 234 => .C_ADDI16SP (9)
  | 236 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_618c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_95e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_892e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_390c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ca5f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89aa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_04893503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_cd09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00ac82b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0002b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04593423 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f52f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_b7d5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_13093503 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_cd09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00ac82b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0002b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12593823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f34f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_b7d5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_419902b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c91f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7a66 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_089fb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01429963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01893303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_086fb4a3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a035 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_537d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02628463 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8516 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8aa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0c8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c3ff60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9566 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01853283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_ff4291e3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01893303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00653c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00092223 s landing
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

end Quic.StreamFree.RISCV64
