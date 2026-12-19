import Proofs.QuicOnCRRISCV64Decode

noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnCR.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_LD (1, cr 3, cr 5)
  | 2 => .C_LD (0, cr 3, cr 3)
  | 4 => .BTYPE (324, r 13, r 11, .BGEU)
  | 8 => .RTYPE (r 11, r 10, r 28, .ADD)
  | 12 => .LOAD (0, r 28, r 17, true, 1)
  | 16 => .ITYPE (365, r 0, r 5, .ADDI)
  | 20 => .BTYPE (8, r 0, r 17, .BEQ)
  | 24 => .ITYPE (303, r 0, r 5, .ADDI)
  | 28 => .C_ADD (r 11, r 17)
  | 30 => .C_ADDI (1, r 11)
  | 32 => .ITYPE (2, r 11, r 14, .ADDI)
  | 36 => .BTYPE (292, r 14, r 13, .BLTU)
  | 40 => .RTYPE (r 11, r 10, r 28, .ADD)
  | 44 => .LOAD (0, r 28, r 16, true, 1)
  | 48 => .C_SLLI (8, r 16)
  | 50 => .LOAD (1, r 28, r 6, true, 1)
  | 54 => .C_ADD (r 16, r 6)
  | 56 => .C_ADD (r 16, r 14)
  | 58 => .BTYPE (270, r 16, r 13, .BLTU)
  | 62 => .BTYPE (6, r 13, r 16, .BEQ)
  | 66 => .C_LI (1, r 5)
  | 68 => .C_MV (r 13, r 16)
  | 70 => .C_MV (r 11, r 14)
  | 72 => .BTYPE (250, r 13, r 11, .BEQ)
  | 76 => .ITYPE (4, r 11, r 16, .ADDI)
  | 80 => .BTYPE (248, r 16, r 13, .BLTU)
  | 84 => .RTYPE (r 11, r 10, r 28, .ADD)
  | 88 => .LOAD (0, r 28, r 15, true, 1)
  | 92 => .C_SLLI (8, r 15)
  | 94 => .LOAD (1, r 28, r 6, true, 1)
  | 98 => .C_ADD (r 15, r 6)
  | 100 => .RTYPE (r 11, r 10, r 28, .ADD)
  | 104 => .LOAD (2, r 28, r 17, true, 1)
  | 108 => .C_SLLI (8, r 17)
  | 110 => .LOAD (3, r 28, r 6, true, 1)
  | 114 => .C_ADD (r 17, r 6)
  | 116 => .C_ADD (r 16, r 17)
  | 118 => .BTYPE (210, r 16, r 13, .BLTU)
  | 122 => .ITYPE (303, r 0, r 30, .ADDI)
  | 126 => .BTYPE (192, r 30, r 5, .BEQ)
  | 130 => .C_MV (r 7, r 14)
  | 132 => .BTYPE (46, r 11, r 7, .BEQ)
  | 136 => .RTYPE (r 7, r 10, r 28, .ADD)
  | 140 => .LOAD (0, r 28, r 17, true, 1)
  | 144 => .C_SLLI (8, r 17)
  | 146 => .LOAD (1, r 28, r 6, true, 1)
  | 150 => .C_ADD (r 17, r 6)
  | 152 => .BTYPE (162, r 15, r 17, .BEQ)
  | 156 => .RTYPE (r 7, r 10, r 28, .ADD)
  | 160 => .LOAD (2, r 28, r 17, true, 1)
  | 164 => .C_SLLI (8, r 17)
  | 166 => .LOAD (3, r 28, r 6, true, 1)
  | 170 => .C_ADD (r 17, r 6)
  | 172 => .C_ADD (r 7, r 17)
  | 174 => .C_ADDI (4, r 7)
  | 176 => .C_J (-22)
  | 178 => .C_LI (1, r 30)
  | 180 => .BTYPE (138, r 30, r 5, .BEQ)
  | 184 => .C_LI (13, r 30)
  | 186 => .BTYPE (42, r 30, r 15, .BEQ)
  | 190 => .ITYPE (57, r 0, r 30, .ADDI)
  | 194 => .BTYPE (124, r 15, r 30, .BLTU)
  | 198 => .UTYPE (66847, r 17, .LUI)
  | 202 => .C_SLLI (15, r 17)
  | 204 => .ITYPE (231, r 17, r 17, .ADDI)
  | 208 => .C_SLLI (14, r 17)
  | 210 => .ITYPE (1027, r 17, r 17, .ADDI)
  | 214 => .RTYPE (r 15, r 17, r 17, .SRL)
  | 218 => .ITYPE (1, r 17, r 29, .ANDI)
  | 222 => .BTYPE (92, r 0, r 29, .BNE)
  | 226 => .C_J (46)
  | 228 => .ITYPE (306, r 0, r 5, .ADDI)
  | 232 => .ITYPE (8, r 11, r 7, .ADDI)
  | 236 => .BTYPE (82, r 7, r 16, .BLTU)
  | 240 => .RTYPE (r 11, r 10, r 28, .ADD)
  | 244 => .LOAD (4, r 28, r 17, true, 1)
  | 248 => .C_SLLI (8, r 17)
  | 250 => .LOAD (5, r 28, r 6, true, 1)
  | 254 => .C_ADD (r 17, r 6)
  | 256 => .ITYPE (1, r 17, r 29, .ANDI)
  | 260 => .BTYPE (58, r 0, r 29, .BNE)
  | 264 => .ITYPE (6, r 11, r 7, .ADDI)
  | 268 => .C_ADD (r 17, r 7)
  | 270 => .BTYPE (48, r 16, r 17, .BNE)
  | 274 => .ITYPE (296, r 0, r 5, .ADDI)
  | 278 => .RTYPE (r 7, r 10, r 28, .ADD)
  | 282 => .LOAD (0, r 28, r 17, true, 1)
  | 286 => .C_SLLI (8, r 17)
  | 288 => .LOAD (1, r 28, r 6, true, 1)
  | 292 => .C_ADD (r 17, r 6)
  | 294 => .ITYPE (1027, r 0, r 30, .ADDI)
  | 298 => .BTYPE (12, r 30, r 17, .BEQ)
  | 302 => .C_ADDI (2, r 7)
  | 304 => .BTYPE ((-26), r 16, r 7, .BNE)
  | 308 => .C_J (5)
  | 310 => .C_LI (0, r 5)
  | 312 => .C_J (3)
  | 314 => .ITYPE (303, r 0, r 5, .ADDI)
  | 318 => .C_MV (r 11, r 16)
  | 320 => .C_J (-124)
  | 322 => .C_LI (1, r 30)
  | 324 => .BTYPE (8, r 30, r 5, .BNE)
  | 328 => .ITYPE (306, r 0, r 5, .ADDI)
  | 332 => .STORE (0, r 5, r 12, 8)
  | 336 => .C_LI (0, r 10)
  | 338 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_6594 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_618c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_14d5f263 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00b50e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_16d00293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00088463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12f00293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_95c6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00258713 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12e6e263 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00b50e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4803 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0822 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_001e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_981a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_983a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_1106e763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d80363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_86c2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85ba s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0ed58d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00458813 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0f06ec63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00b50e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4783 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_07a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_001e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_979a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b50e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_002e4883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_003e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9846 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d06e963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12f00f13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0de28063 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_83ba s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02b38763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00750e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_001e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0af88163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00750e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_002e4883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_003e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_93c6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0391 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfd1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4f05 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_09e28563 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4f35 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03e78563 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03900f13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06ff6e63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1051f8b7 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08be s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0e788893 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08ba s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_40388893 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f8d8b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0018fe93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_040e9e63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a8b1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_13200293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00858393 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04786963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00b50e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_004e4883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0018fe93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_020e9d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00658393 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03089863 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12800293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00750e33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000e4883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_08a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_001e4303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_989a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_40300f13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01e88663 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0389 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ff0393e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a029 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4281 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a019 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_12f00293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_85c2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_b721 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4f05 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01e29463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_13200293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00563023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnCR.RISCV64
