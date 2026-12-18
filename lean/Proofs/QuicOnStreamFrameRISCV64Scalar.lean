import Proofs.QuicOnStreamFrameRISCV64Decode

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnStreamFrame.Registered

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
  | 28 => .C_MV (r 9, r 10)
  | 30 => .C_MV (r 18, r 11)
  | 32 => .C_MV (r 19, r 12)
  | 34 => .C_MV (r 20, r 13)
  | 36 => .LOAD (16, r 18, r 21, false, 8)
  | 40 => .LOAD (24, r 18, r 5, false, 8)
  | 44 => .RTYPE (r 5, r 21, r 22, .ADD)
  | 48 => .BTYPE (122, r 21, r 22, .BLTU)
  | 52 => .SHIFTIOP (62, r 22, r 5, .SRLI)
  | 56 => .BTYPE (114, r 0, r 5, .BNE)
  | 60 => .C_MV (r 12, r 20)
  | 62 => .JAL ((-430), r 1)
  | 66 => .LOAD (8, r 20, r 23, false, 8)
  | 70 => .BTYPE (110, r 0, r 23, .BEQ)
  | 74 => .RTYPE (r 23, r 9, r 24, .ADD)
  | 78 => .LOAD (48, r 24, r 5, false, 8)
  | 82 => .ITYPE (256, r 5, r 5, .ANDI)
  | 86 => .BTYPE (94, r 0, r 5, .BNE)
  | 90 => .LOAD (40, r 18, r 5, false, 8)
  | 94 => .C_SDSP (14, r 22)
  | 96 => .C_SDSP (15, r 5)
  | 98 => .C_MV (r 10, r 24)
  | 100 => .LOAD (0, r 18, r 5, false, 8)
  | 104 => .RTYPE (r 5, r 9, r 11, .ADD)
  | 108 => .C_ADDI4SPN (cr 4, 28)
  | 110 => .C_MV (r 13, r 20)
  | 112 => .JAL ((-224), r 1)
  | 116 => .LOAD (0, r 20, r 5, false, 8)
  | 120 => .BTYPE (60, r 0, r 5, .BNE)
  | 124 => .LOAD (312, r 24, r 5, false, 8)
  | 128 => .BTYPE (6, r 5, r 21, .BLTU)
  | 132 => .C_MV (r 5, r 21)
  | 134 => .BTYPE (46, r 22, r 5, .BGEU)
  | 138 => .RTYPE (r 21, r 5, r 6, .SUB)
  | 142 => .LOAD (32, r 18, r 7, false, 8)
  | 146 => .C_ADD (r 6, r 7)
  | 148 => .C_SDSP (14, r 23)
  | 150 => .C_SDSP (15, r 5)
  | 152 => .C_SDSP (16, r 22)
  | 154 => .C_SDSP (17, r 6)
  | 156 => .C_MV (r 10, r 9)
  | 158 => .C_ADDI4SPN (cr 3, 28)
  | 160 => .C_MV (r 12, r 19)
  | 162 => .C_MV (r 13, r 20)
  | 164 => .JAL (60, r 1)
  | 168 => .C_J (6)
  | 170 => .C_LI (3, r 5)
  | 172 => .STORE (0, r 5, r 20, 8)
  | 176 => .STORE (8, r 0, r 20, 8)
  | 180 => .C_LI (0, r 10)
  | 182 => .C_LDSP (0, r 1)
  | 184 => .C_LDSP (1, r 8)
  | 186 => .C_LDSP (2, r 9)
  | 188 => .C_LDSP (3, r 18)
  | 190 => .C_LDSP (4, r 19)
  | 192 => .C_LDSP (5, r 20)
  | 194 => .C_LDSP (6, r 21)
  | 196 => .C_LDSP (7, r 22)
  | 198 => .C_LDSP (8, r 23)
  | 200 => .C_LDSP (9, r 24)
  | 202 => .C_LDSP (10, r 25)
  | 204 => .C_LDSP (11, r 26)
  | 206 => .C_LDSP (12, r 27)
  | 208 => .C_ADDI16SP (9)
  | 210 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_892e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89b2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8a36 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01093a83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01893283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005a8b33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_075b6d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03eb5293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06029963 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8652 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_e53ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_008a3b83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_060b8763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01748c33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_030c3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1002f293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04029f63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02893283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8da s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fc96 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8562 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00093283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005485b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_86d2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f21ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000a3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02029e63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_138c3283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005ae363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_82d6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0362f763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_41528333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02093383 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_931e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8de s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fc96 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e15a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e51a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_864e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_86d2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03c000ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a031 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_428d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005a3023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000a3423 s landing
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

end Quic.OnStreamFrame.RISCV64
