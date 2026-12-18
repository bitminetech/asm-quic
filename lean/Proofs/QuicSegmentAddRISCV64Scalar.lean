import Proofs.QuicSegmentAddRISCV64Decode

noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.SegmentAdd.Registered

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
  | 30 => .C_MV (r 9, r 13)
  | 32 => .LOAD (0, r 11, r 5, false, 8)
  | 36 => .LOAD (8, r 11, r 19, false, 8)
  | 40 => .LOAD (16, r 11, r 21, false, 8)
  | 44 => .LOAD (24, r 11, r 6, false, 8)
  | 48 => .RTYPE (r 6, r 12, r 20, .ADD)
  | 52 => .RTYPE (r 5, r 25, r 22, .ADD)
  | 56 => .ITYPE (304, r 22, r 22, .ADDI)
  | 60 => .BTYPE (134, r 21, r 19, .BGEU)
  | 64 => .LOAD (0, r 22, r 23, false, 8)
  | 68 => .BTYPE (48, r 0, r 23, .BEQ)
  | 72 => .RTYPE (r 23, r 25, r 5, .ADD)
  | 76 => .LOAD (8, r 5, r 6, false, 8)
  | 80 => .LOAD (16, r 5, r 7, false, 8)
  | 84 => .C_ADD (r 7, r 6)
  | 86 => .BTYPE (20, r 7, r 19, .BGEU)
  | 90 => .BTYPE (20, r 6, r 19, .BLTU)
  | 94 => .BTYPE (100, r 21, r 7, .BGEU)
  | 98 => .RTYPE (r 19, r 7, r 28, .SUB)
  | 102 => .C_ADD (r 20, r 28)
  | 104 => .C_MV (r 19, r 7)
  | 106 => .C_MV (r 22, r 5)
  | 108 => .C_J (-24)
  | 110 => .C_MV (r 24, r 6)
  | 112 => .BTYPE (6, r 6, r 21, .BGEU)
  | 116 => .C_MV (r 24, r 21)
  | 118 => .RTYPE (r 19, r 24, r 10, .SUB)
  | 122 => .C_ADDI (24, r 10)
  | 124 => .C_SDSP (14, r 10)
  | 126 => .C_MV (r 10, r 25)
  | 128 => .C_ADDI4SPN (cr 3, 28)
  | 130 => .C_ADDI4SPN (cr 4, 30)
  | 132 => .JAL (-42244, r 1)
  | 136 => .C_LDSP (15, r 10)
  | 138 => .C_BEQZ (26, cr 2)
  | 140 => .RTYPE (r 10, r 25, r 5, .ADD)
  | 144 => .STORE (0, r 23, r 5, 8)
  | 148 => .STORE (8, r 19, r 5, 8)
  | 152 => .RTYPE (r 19, r 24, r 6, .SUB)
  | 156 => .STORE (16, r 6, r 5, 8)
  | 160 => .STORE (0, r 10, r 22, 8)
  | 164 => .C_MV (r 22, r 5)
  | 166 => .C_ADDI (24, r 5)
  | 168 => .LOAD (0, r 20, r 7, true, 1)
  | 172 => .STORE (0, r 7, r 5, 1)
  | 176 => .C_ADDI (1, r 20)
  | 178 => .C_ADDI (1, r 5)
  | 180 => .C_ADDI (-1, r 6)
  | 182 => .BTYPE (-14, r 0, r 6, .BNE)
  | 186 => .C_MV (r 19, r 24)
  | 188 => .C_J (-64)
  | 190 => .C_LI (1, r 5)
  | 192 => .C_J (2)
  | 194 => .C_LI (0, r 5)
  | 196 => .STORE (0, r 5, r 9, 8)
  | 200 => .C_LI (0, r 10)
  | 202 => .C_LDSP (0, r 1)
  | 204 => .C_LDSP (1, r 8)
  | 206 => .C_LDSP (2, r 9)
  | 208 => .C_LDSP (3, r 18)
  | 210 => .C_LDSP (4, r 19)
  | 212 => .C_LDSP (5, r 20)
  | 214 => .C_LDSP (6, r 21)
  | 216 => .C_LDSP (7, r 22)
  | 218 => .C_LDSP (8, r 23)
  | 220 => .C_LDSP (9, r 24)
  | 222 => .C_LDSP (10, r 25)
  | 224 => .C_LDSP (11, r 26)
  | 226 => .C_LDSP (12, r 27)
  | 228 => .C_ADDI16SP 8
  | 230 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84b6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b983 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0105ba83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0185b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00660a33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005c8b33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_130b0b13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0959f363 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000b3b83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_020b8863 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_017c82b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0082b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0102b383 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_939a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0079fa63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0069ea63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0753f263 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_41338e33 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9a72 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_899e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8b16 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8c1a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_006af363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8c56 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_413c0533 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0561 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_afdf50ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_c915 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00ac82b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0172b023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0132b423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_413c0333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0062b823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00ab3023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8b16 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_02e1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_000a4383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00728023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0a05 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_137d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fe0319e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_89e2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_b741 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4281 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0054b023 s landing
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

end Quic.SegmentAdd.RISCV64
