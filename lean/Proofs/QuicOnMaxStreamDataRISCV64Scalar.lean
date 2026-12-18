import Proofs.QuicOnMaxStreamDataRISCV64Decode

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnMaxStreamData.Registered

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
  | 30 => .JAL (-1214, r 1)
  | 34 => .LOAD (8, r 18, r 11, false, 8)
  | 38 => .C_BEQZ (12, cr 3)
  | 40 => .C_ADD (r 11, r 9)
  | 42 => .C_LD (15, cr 3, cr 4)
  | 44 => .RTYPE (r 19, r 12, r 13, .SLTU)
  | 48 => .RTYPE (r 13, r 0, r 13, .SUB)
  | 52 => .RTYPE (r 19, r 12, r 14, .XOR)
  | 56 => .C_AND (cr 6, cr 5)
  | 58 => .C_XOR (cr 4, cr 6)
  | 60 => .C_SD (15, cr 3, cr 4)
  | 62 => .C_LDSP (0, r 1)
  | 64 => .C_LDSP (1, r 8)
  | 66 => .C_LDSP (2, r 9)
  | 68 => .C_LDSP (3, r 18)
  | 70 => .C_LDSP (4, r 19)
  | 72 => .C_LDSP (5, r 20)
  | 74 => .C_LDSP (6, r 21)
  | 76 => .C_LDSP (7, r 22)
  | 78 => .C_LDSP (8, r 23)
  | 80 => .C_LDSP (9, r 24)
  | 82 => .C_ADDI16SP (7)
  | 84 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_b43ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00893583 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_cd81 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_95a6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7db0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_013636b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_40d006b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01364733 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8f75 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8e39 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fdb0 s compressed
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

end Quic.OnMaxStreamData.RISCV64
