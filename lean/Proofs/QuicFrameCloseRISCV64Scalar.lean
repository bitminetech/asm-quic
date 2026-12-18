import Proofs.QuicFrameCloseRISCV64Decode

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameClose.Registered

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
  | 22 => .C_SDSP (10, r 25)
  | 24 => .C_SDSP (11, r 26)
  | 26 => .C_SDSP (12, r 27)
  | 28 => .C_MV (r 9, r 12)
  | 30 => .C_MV (r 18, r 13)
  | 32 => .C_MV (r 19, r 11)
  | 34 => .C_ADDI4SPN (cr 4, 28)
  | 36 => .JAL (-1172, r 1)
  | 40 => .C_BNEZ (25, cr 2)
  | 42 => .LOAD (8, r 19, r 5, false, 8)
  | 46 => .C_LDSP (17, r 6)
  | 48 => .RTYPE (r 6, r 5, r 5, .SUB)
  | 52 => .C_LDSP (16, r 6)
  | 54 => .BTYPE (34, r 6, r 5, .BLTU)
  | 58 => .C_LI (2, r 5)
  | 60 => .STORE (88, r 5, r 9, 8)
  | 64 => .C_MV (r 10, r 9)
  | 66 => .C_MV (r 11, r 18)
  | 68 => .C_ADDI4SPN (cr 4, 28)
  | 70 => .LOAD (16, r 19, r 5, false, 8)
  | 74 => .C_LI (28, r 6)
  | 76 => .BTYPE (6, r 6, r 5, .BEQ)
  | 80 => .C_ADDI4SPN (cr 4, 30)
  | 82 => .JAL (-17714, r 1)
  | 86 => .C_J (2)
  | 88 => .C_LI (2, r 10)
  | 90 => .C_LDSP (0, r 1)
  | 92 => .C_LDSP (1, r 8)
  | 94 => .C_LDSP (2, r 9)
  | 96 => .C_LDSP (3, r 18)
  | 98 => .C_LDSP (4, r 19)
  | 100 => .C_LDSP (5, r 20)
  | 102 => .C_LDSP (6, r 21)
  | 104 => .C_LDSP (7, r 22)
  | 106 => .C_LDSP (8, r 23)
  | 108 => .C_LDSP (9, r 24)
  | 110 => .C_LDSP (10, r 25)
  | 112 => .C_LDSP (11, r 26)
  | 114 => .C_LDSP (12, r 27)
  | 116 => .C_ADDI16SP (10)
  | 118 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_e8e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ecea s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f0ee s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_84b2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8936 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_b6dff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e90d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_632a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_406282b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_630a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0262e163 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4289 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0454bc23 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0109b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4371 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00628363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_acffb0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4509 s compressed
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
    exact decode_610d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.FrameClose.RISCV64
