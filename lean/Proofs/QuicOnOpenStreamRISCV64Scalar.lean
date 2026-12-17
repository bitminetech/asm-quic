import Proofs.QuicOnOpenStreamRISCV64Decode

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnOpenStream.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-10)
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
  | 22 => .C_MV (r 21, r 10)
  | 24 => .C_MV (r 18, r 11)
  | 26 => .C_MV (r 19, r 12)
  | 28 => .ITYPE (16, r 10, r 11, .ADDI)
  | 32 => .C_MV (r 10, r 18)
  | 34 => .C_ADDI4SPN (cr 4, 20)
  | 36 => .JAL (-38660, r 1)
  | 40 => .C_LDSP (10, r 10)
  | 42 => .C_BEQZ (25, cr 2)
  | 44 => .RTYPE (r 10, r 18, r 9, .ADD)
  | 48 => .LOAD (8, r 9, r 5, false, 8)
  | 52 => .C_LI (2, r 6)
  | 54 => .BTYPE (38, r 6, r 5, .BNE)
  | 58 => .C_LI (-1, r 5)
  | 60 => .C_SDSP (11, r 5)
  | 62 => .LOAD (24, r 21, r 5, false, 8)
  | 66 => .C_SDSP (12, r 5)
  | 68 => .C_MV (r 10, r 18)
  | 70 => .C_ADDI4SPN (cr 3, 20)
  | 72 => .JAL (-712, r 1)
  | 76 => .C_BNEZ (8, cr 2)
  | 78 => .C_MV (r 10, r 18)
  | 80 => .C_LDSP (10, r 11)
  | 82 => .C_SDSP (14, r 11)
  | 84 => .C_ADDI4SPN (cr 3, 28)
  | 86 => .JAL (-182, r 1)
  | 90 => .C_J (22)
  | 92 => .C_LI (6, r 10)
  | 94 => .ITYPE (40, r 0, r 11, .ADDI)
  | 98 => .C_SDSP (16, r 10)
  | 100 => .C_SDSP (17, r 11)
  | 102 => .C_MV (r 10, r 19)
  | 104 => .C_ADDI4SPN (cr 3, 32)
  | 106 => .C_ADDI4SPN (cr 4, 36)
  | 108 => .JAL (-38940, r 1)
  | 112 => .C_BNEZ (11, cr 2)
  | 114 => .C_LDSP (18, r 6)
  | 116 => .C_ADD (r 6, r 19)
  | 118 => .LOAD (16, r 21, r 5, false, 8)
  | 122 => .STORE (24, r 5, r 6, 8)
  | 126 => .LOAD (24, r 21, r 5, false, 8)
  | 130 => .STORE (32, r 5, r 6, 8)
  | 134 => .C_LDSP (0, r 1)
  | 136 => .C_LDSP (1, r 8)
  | 138 => .C_LDSP (2, r 9)
  | 140 => .C_LDSP (3, r 18)
  | 142 => .C_LDSP (4, r 19)
  | 144 => .C_LDSP (5, r 20)
  | 146 => .C_LDSP (6, r 21)
  | 148 => .C_LDSP (7, r 22)
  | 150 => .C_LDSP (8, r 23)
  | 152 => .C_LDSP (9, r 24)
  | 154 => .C_ADDI16SP (10)
  | 156 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_7135 s compressed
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
    exact decode_8aaa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_892e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89b2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01050593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8fdf60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6546 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_c90d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00a904b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0084b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4309 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02629363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ec96 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_018ab283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f096 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_088c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d39ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e901 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_65c6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f4bff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a035 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4519 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02800593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e12a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_010c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0910 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fe4f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e919 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_634a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_934e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_010ab283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00533c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_018ab283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02533023 s landing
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
    exact decode_610d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnOpenStream.RISCV64
