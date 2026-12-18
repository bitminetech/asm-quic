import Proofs.QuicOnStopSendingRISCV64Decode

noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnStopSending.Registered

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
  | 22 => .C_MV (r 9, r 10)
  | 24 => .C_MV (r 18, r 12)
  | 26 => .LOAD (16, r 11, r 19, false, 8)
  | 30 => .JAL (-1070, r 1)
  | 34 => .LOAD (8, r 18, r 11, false, 8)
  | 38 => .C_BEQZ (34, cr 3)
  | 40 => .C_ADD (r 11, r 9)
  | 42 => .LOAD (48, r 11, r 5, false, 8)
  | 46 => .C_MV (r 6, r 5)
  | 48 => .C_LI (1, r 31)
  | 50 => .C_SLLI (11, r 31)
  | 52 => .RTYPE (r 31, r 6, r 6, .AND)
  | 56 => .BTYPE (50, r 0, r 6, .BNE)
  | 60 => .STORE (56, r 19, r 11, 8)
  | 64 => .STORE (64, r 19, r 11, 8)
  | 68 => .C_LI (5, r 31)
  | 70 => .C_SLLI (9, r 31)
  | 72 => .RTYPE (r 31, r 5, r 5, .OR)
  | 76 => .C_MV (r 6, r 5)
  | 78 => .C_LUI (4, r 31)
  | 80 => .RTYPE (r 31, r 6, r 6, .AND)
  | 84 => .BTYPE (8, r 0, r 6, .BNE)
  | 88 => .ITYPE (8, r 5, r 5, .ORI)
  | 92 => .STORE (48, r 5, r 11, 8)
  | 96 => .C_MV (r 10, r 9)
  | 98 => .ITYPE (8, r 18, r 11, .ADDI)
  | 102 => .JAL (-2262, r 1)
  | 106 => .C_LDSP (0, r 1)
  | 108 => .C_LDSP (1, r 8)
  | 110 => .C_LDSP (2, r 9)
  | 112 => .C_LDSP (3, r 18)
  | 114 => .C_LDSP (4, r 19)
  | 116 => .C_LDSP (5, r 20)
  | 118 => .C_LDSP (6, r 21)
  | 120 => .C_LDSP (7, r 22)
  | 122 => .C_LDSP (8, r 23)
  | 124 => .C_LDSP (9, r 24)
  | 126 => .C_ADDI16SP (7)
  | 128 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8932 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0105b983 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_bd3ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00893583 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c1b1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_95a6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0305b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8316 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4f85 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0fae s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01f37333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02031963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0335bc23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0535b023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4f95 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0fa6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01f2e2b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8316 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6f91 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01f37333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00031463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0082e293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0255b823 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00890593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_f2aff0ef s landing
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
    exact decode_6165 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnStopSending.RISCV64
