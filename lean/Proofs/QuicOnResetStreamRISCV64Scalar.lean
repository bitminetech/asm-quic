import Proofs.QuicOnResetStreamRISCV64Decode

noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnResetStream.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-7)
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
  | 28 => .C_MV (r 9, r 10)
  | 30 => .C_MV (r 18, r 12)
  | 32 => .C_MV (r 19, r 11)
  | 34 => .JAL (-882, r 1)
  | 38 => .LOAD (8, r 18, r 11, false, 8)
  | 42 => .C_BEQZ (58, cr 3)
  | 44 => .RTYPE (r 11, r 9, r 20, .ADD)
  | 48 => .LOAD (48, r 20, r 5, false, 8)
  | 52 => .ITYPE (256, r 5, r 5, .ANDI)
  | 56 => .BTYPE (102, r 0, r 5, .BNE)
  | 60 => .LOAD (0, r 19, r 5, false, 8)
  | 64 => .RTYPE (r 5, r 9, r 21, .ADD)
  | 68 => .C_MV (r 10, r 20)
  | 70 => .C_MV (r 11, r 21)
  | 72 => .ITYPE (24, r 19, r 12, .ADDI)
  | 76 => .C_MV (r 13, r 18)
  | 78 => .JAL (-670, r 1)
  | 82 => .LOAD (0, r 18, r 5, false, 8)
  | 86 => .BTYPE (72, r 0, r 5, .BNE)
  | 90 => .LOAD (16, r 19, r 5, false, 8)
  | 94 => .STORE (56, r 5, r 20, 8)
  | 98 => .LOAD (24, r 19, r 28, false, 8)
  | 102 => .LOAD (312, r 20, r 5, false, 8)
  | 106 => .RTYPE (r 5, r 28, r 6, .SUB)
  | 110 => .ITYPE (2047, r 21, r 31, .ADDI)
  | 114 => .LOAD (97, r 31, r 7, false, 8)
  | 118 => .C_ADD (r 7, r 6)
  | 120 => .ITYPE (2047, r 21, r 31, .ADDI)
  | 124 => .STORE (97, r 7, r 31, 8)
  | 128 => .STORE (312, r 28, r 20, 8)
  | 132 => .LOAD (48, r 20, r 5, false, 8)
  | 136 => .ITYPE (264, r 5, r 5, .ORI)
  | 140 => .ITYPE (4091, r 5, r 5, .ANDI)
  | 144 => .STORE (48, r 5, r 20, 8)
  | 148 => .C_MV (r 10, r 9)
  | 150 => .ITYPE (8, r 18, r 11, .ADDI)
  | 154 => .JAL (-1994, r 1)
  | 158 => .C_LDSP (0, r 1)
  | 160 => .C_LDSP (1, r 8)
  | 162 => .C_LDSP (2, r 9)
  | 164 => .C_LDSP (3, r 18)
  | 166 => .C_LDSP (4, r 19)
  | 168 => .C_LDSP (5, r 20)
  | 170 => .C_LDSP (6, r 21)
  | 172 => .C_LDSP (7, r 22)
  | 174 => .C_LDSP (8, r 23)
  | 176 => .C_LDSP (9, r 24)
  | 178 => .C_LDSP (10, r 25)
  | 180 => .C_LDSP (11, r 26)
  | 182 => .C_LDSP (12, r 27)
  | 184 => .C_ADDI16SP (7)
  | 186 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_7159 s compressed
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
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8932 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89ae s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c8fff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00893583 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c9b5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b48a33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_030a3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1002f293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06029363 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00548ab3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8552 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85d6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01898613 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_86ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d63ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00093283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04029463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0109b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025a3c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0189be03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_138a3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405e0333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ffa8f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_061fb383 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_939a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7ffa8f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_067fb0a3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_13ca3c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_030a3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1082e293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_ffb2f293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025a3823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00890593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_837ff0ef s landing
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
    exact decode_6165 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnResetStream.RISCV64
