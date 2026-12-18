import Proofs.QuicPeerStreamRISCV64Decode

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PeerStream.Registered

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
  | 28 => .C_MV (r 22, r 10)
  | 30 => .C_MV (r 21, r 12)
  | 32 => .LOAD (0, r 11, r 5, false, 8)
  | 36 => .LOAD (8, r 11, r 18, false, 8)
  | 40 => .RTYPE (r 5, r 22, r 9, .ADD)
  | 44 => .C_SDSP (14, r 5)
  | 46 => .C_LI (0, r 13)
  | 48 => .ITYPE (2, r 18, r 14, .ANDI)
  | 52 => .C_BNEZ (29, cr 6)
  | 54 => .ITYPE (8, r 11, r 12, .ADDI)
  | 58 => .C_LUI (1, r 11)
  | 60 => .ITYPE (2184, r 11, r 11, .ADDI)
  | 64 => .C_ADD (r 11, r 9)
  | 66 => .C_ADDI4SPN (cr 5, 30)
  | 68 => .JAL (-2100, r 1)
  | 72 => .C_LDSP (15, r 13)
  | 74 => .C_LI (-1, r 14)
  | 76 => .BTYPE (110, r 14, r 13, .BNE)
  | 80 => .C_LI (0, r 13)
  | 82 => .ITYPE (1, r 18, r 14, .ANDI)
  | 86 => .C_LD (2, cr 1, cr 7)
  | 88 => .SHIFTIOP (2, r 18, r 19, .SRLI)
  | 92 => .ITYPE (2040, r 9, r 9, .ADDI)
  | 96 => .BTYPE (18, r 15, r 14, .BNE)
  | 100 => .C_LD (14, cr 1, cr 6)
  | 102 => .BTYPE (84, r 14, r 19, .BLTU)
  | 106 => .C_LI (5, r 10)
  | 108 => .C_J (39)
  | 110 => .C_LI (4, r 10)
  | 112 => .C_J (37)
  | 114 => .C_LD (16, cr 1, cr 6)
  | 116 => .BTYPE (-6, r 14, r 19, .BGEU)
  | 120 => .LOAD (120, r 9, r 20, false, 8)
  | 124 => .BTYPE (62, r 20, r 19, .BLTU)
  | 128 => .ITYPE (1, r 18, r 18, .ANDI)
  | 132 => .SHIFTIOP (2, r 20, r 10, .SLLI)
  | 136 => .RTYPE (r 18, r 10, r 10, .OR)
  | 140 => .C_SDSP (15, r 10)
  | 142 => .C_SDSP (16, r 0)
  | 144 => .C_MV (r 10, r 22)
  | 146 => .C_ADDI4SPN (cr 3, 28)
  | 148 => .JAL (-2660, r 1)
  | 152 => .C_BNEZ (15, cr 2)
  | 154 => .C_ADDI (1, r 20)
  | 156 => .STORE (120, r 20, r 9, 8)
  | 160 => .BTYPE (-28, r 20, r 19, .BGEU)
  | 164 => .C_LD (18, cr 1, cr 5)
  | 166 => .ITYPE (352, r 0, r 14, .ADDI)
  | 170 => .MUL (r 14, r 13, r 13, mulLow)
  | 174 => .LOAD (928, r 22, r 14, false, 8)
  | 178 => .C_ADD (r 13, r 14)
  | 180 => .C_J (3)
  | 182 => .C_LI (1, r 10)
  | 184 => .C_LI (0, r 13)
  | 186 => .STORE (0, r 10, r 21, 8)
  | 190 => .STORE (8, r 13, r 21, 8)
  | 194 => .C_LI (0, r 10)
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
  | 216 => .C_LDSP (10, r 25)
  | 218 => .C_LDSP (11, r 26)
  | 220 => .C_LDSP (12, r 27)
  | 222 => .C_ADDI16SP (9)
  | 224 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_8b2a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8ab2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b903 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005b04b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4681 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00297713 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_ef0d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00858613 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6585 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_88858593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_95a6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b4 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fccff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_76e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_577d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06e69763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4681 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00197713 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_689c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00295993 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7f848493 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f71963 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_78b8 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_04e9ea63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4515 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a0b9 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4511 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a0a9 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_60d8 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fee9fde3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0784ba03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0349ef63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00197913 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_002a1513 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01256533 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_fcaa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e102 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_855a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d9cff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_ed19 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0a05 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0744bc23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_ff49f2e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_68d4 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_16000713 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02e686b3 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_3a0b3703 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_96ba s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a019 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4681 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00aab023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00dab423 s landing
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

end Quic.PeerStream.RISCV64
