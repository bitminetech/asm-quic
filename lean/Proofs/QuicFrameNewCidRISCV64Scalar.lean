import Proofs.QuicFrameNewCidRISCV64Decode

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameNewCid.Registered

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
  | 22 => .C_MV (r 9, r 10)
  | 24 => .C_MV (r 18, r 12)
  | 26 => .C_MV (r 19, r 13)
  | 28 => .LOAD (0, r 11, r 7, false, 8)
  | 32 => .LOAD (8, r 11, r 5, false, 8)
  | 36 => .C_LD (2, cr 3, cr 3)
  | 38 => .C_SDSP (10, r 7)
  | 40 => .C_MV (r 10, r 18)
  | 42 => .C_ADDI4SPN (cr 4, 22)
  | 44 => .C_LI (16, r 6)
  | 46 => .BTYPE (424, r 11, r 5, .BGEU)
  | 50 => .RTYPE (r 5, r 10, r 17, .ADD)
  | 54 => .LOAD (0, r 17, r 13, true, 1)
  | 58 => .SHIFTIOP (6, r 13, r 14, .SRLI)
  | 62 => .C_LI (1, r 16)
  | 64 => .RTYPE (r 14, r 16, r 14, .SLL)
  | 68 => .RTYPE (r 5, r 11, r 15, .SUB)
  | 72 => .BTYPE (398, r 14, r 15, .BLTU)
  | 76 => .C_ADD (r 14, r 5)
  | 78 => .ITYPE (63, r 13, r 15, .ANDI)
  | 82 => .C_ADDI (1, r 5)
  | 84 => .BTYPE (22, r 14, r 5, .BGEU)
  | 88 => .RTYPE (r 5, r 10, r 17, .ADD)
  | 92 => .LOAD (0, r 17, r 17, true, 1)
  | 96 => .C_SLLI (8, r 15)
  | 98 => .RTYPE (r 17, r 15, r 15, .OR)
  | 102 => .C_ADDI (1, r 5)
  | 104 => .C_J (-10)
  | 106 => .C_SD (0, cr 4, cr 7)
  | 108 => .C_ADDI (8, r 12)
  | 110 => .SHIFTIOP (1, r 6, r 6, .SRLI)
  | 114 => .C_LI (4, r 7)
  | 116 => .BTYPE (-70, r 7, r 6, .BNE)
  | 120 => .C_LDSP (11, r 20)
  | 122 => .C_LDSP (10, r 10)
  | 124 => .C_ADD (r 9, r 10)
  | 126 => .BTYPE (344, r 15, r 20, .BLTU)
  | 130 => .BTYPE (340, r 11, r 5, .BGEU)
  | 134 => .RTYPE (r 5, r 18, r 7, .ADD)
  | 138 => .LOAD (0, r 7, r 13, true, 1)
  | 142 => .C_ADDI (1, r 5)
  | 144 => .BTYPE (326, r 0, r 13, .BEQ)
  | 148 => .C_LI (20, r 17)
  | 150 => .BTYPE (320, r 13, r 17, .BLTU)
  | 154 => .RTYPE (r 5, r 11, r 17, .SUB)
  | 158 => .ITYPE (16, r 13, r 11, .ADDI)
  | 162 => .BTYPE (308, r 11, r 17, .BLTU)
  | 166 => .C_ADD (r 11, r 5)
  | 168 => .C_ADD (r 18, r 5)
  | 170 => .LOAD (104, r 9, r 17, false, 8)
  | 174 => .BTYPE (278, r 0, r 17, .BEQ)
  | 178 => .C_LD (28, cr 1, cr 4)
  | 180 => .LOAD (216, r 9, r 17, false, 8)
  | 184 => .BTYPE (6, r 17, r 15, .BGEU)
  | 188 => .C_MV (r 15, r 17)
  | 190 => .C_LD (17, cr 1, cr 6)
  | 192 => .LOAD (192, r 9, r 16, false, 8)
  | 196 => .BTYPE (18, r 15, r 20, .BGEU)
  | 200 => .C_LI (-1, r 7)
  | 202 => .BTYPE (8, r 7, r 12, .BEQ)
  | 206 => .BTYPE (250, r 20, r 12, .BNE)
  | 210 => .C_MV (r 12, r 20)
  | 212 => .C_J (116)
  | 214 => .BTYPE (106, r 15, r 14, .BGEU)
  | 218 => .BTYPE (238, r 15, r 16, .BLTU)
  | 222 => .C_LI (-1, r 7)
  | 224 => .BTYPE (8, r 7, r 12, .BEQ)
  | 228 => .BTYPE (228, r 14, r 12, .BNE)
  | 232 => .C_MV (r 12, r 14)
  | 234 => .LOAD (72, r 9, r 17, false, 8)
  | 238 => .C_LUI (16, r 7)
  | 240 => .RTYPE (r 7, r 17, r 17, .OR)
  | 244 => .STORE (72, r 17, r 9, 8)
  | 248 => .ITYPE (104, r 9, r 10, .ADDI)
  | 252 => .C_LI (-1, r 7)
  | 254 => .BTYPE (114, r 7, r 16, .BEQ)
  | 258 => .LOAD (160, r 9, r 17, false, 8)
  | 262 => .STORE (0, r 17, r 10, 8)
  | 266 => .LOAD (168, r 9, r 17, false, 8)
  | 270 => .STORE (8, r 17, r 10, 8)
  | 274 => .LOAD (176, r 9, r 17, false, 8)
  | 278 => .STORE (16, r 17, r 10, 8)
  | 282 => .LOAD (184, r 9, r 17, false, 8)
  | 286 => .STORE (24, r 17, r 10, 8)
  | 290 => .LOAD (192, r 9, r 17, false, 8)
  | 294 => .STORE (32, r 17, r 10, 8)
  | 298 => .LOAD (200, r 9, r 17, false, 8)
  | 302 => .STORE (40, r 17, r 10, 8)
  | 306 => .LOAD (208, r 9, r 17, false, 8)
  | 310 => .STORE (48, r 17, r 10, 8)
  | 314 => .BTYPE (26, r 16, r 20, .BEQ)
  | 318 => .C_J (23)
  | 320 => .BTYPE (28, r 15, r 16, .BGEU)
  | 324 => .C_LI (-1, r 7)
  | 326 => .BTYPE (8, r 7, r 12, .BEQ)
  | 330 => .BTYPE (126, r 16, r 12, .BNE)
  | 334 => .C_MV (r 12, r 16)
  | 336 => .BTYPE (28, r 14, r 20, .BNE)
  | 340 => .C_LI (-1, r 17)
  | 342 => .STORE (192, r 17, r 9, 8)
  | 346 => .C_J (49)
  | 348 => .BTYPE (96, r 14, r 20, .BEQ)
  | 352 => .BTYPE (92, r 16, r 20, .BEQ)
  | 356 => .C_LI (-1, r 7)
  | 358 => .BTYPE (6, r 7, r 16, .BEQ)
  | 362 => .C_J (47)
  | 364 => .ITYPE (160, r 9, r 10, .ADDI)
  | 368 => .C_SD (0, cr 2, cr 5)
  | 370 => .STORE (8, r 0, r 10, 8)
  | 374 => .STORE (16, r 0, r 10, 8)
  | 378 => .STORE (24, r 0, r 10, 8)
  | 382 => .STORE (32, r 20, r 10, 8)
  | 386 => .C_ADDI (8, r 10)
  | 388 => .C_LI (0, r 5)
  | 390 => .RTYPE (r 5, r 18, r 7, .ADD)
  | 394 => .LOAD (0, r 7, r 17, true, 1)
  | 398 => .RTYPE (r 5, r 10, r 7, .ADD)
  | 402 => .STORE (0, r 17, r 7, 1)
  | 406 => .C_ADDI (1, r 5)
  | 408 => .BTYPE (-18, r 13, r 5, .BLTU)
  | 412 => .C_ADD (r 18, r 13)
  | 414 => .ITYPE (32, r 10, r 10, .ADDI)
  | 418 => .C_LI (0, r 5)
  | 420 => .C_LI (16, r 13)
  | 422 => .RTYPE (r 5, r 18, r 7, .ADD)
  | 426 => .LOAD (0, r 7, r 17, true, 1)
  | 430 => .RTYPE (r 5, r 10, r 7, .ADD)
  | 434 => .STORE (0, r 17, r 7, 1)
  | 438 => .C_ADDI (1, r 5)
  | 440 => .BTYPE (-18, r 13, r 5, .BLTU)
  | 444 => .C_SD (27, cr 1, cr 7)
  | 446 => .C_SD (28, cr 1, cr 4)
  | 448 => .C_LI (0, r 17)
  | 450 => .C_J (4)
  | 452 => .C_LI (10, r 17)
  | 454 => .C_J (2)
  | 456 => .C_LI (9, r 17)
  | 458 => .STORE (0, r 17, r 19, 8)
  | 462 => .STORE (8, r 11, r 19, 8)
  | 466 => .C_LI (0, r 10)
  | 468 => .C_J (2)
  | 470 => .C_LI (2, r 10)
  | 472 => .C_LDSP (0, r 1)
  | 474 => .C_LDSP (1, r 8)
  | 476 => .C_LDSP (2, r 9)
  | 478 => .C_LDSP (3, r 18)
  | 480 => .C_LDSP (4, r 19)
  | 482 => .C_LDSP (5, r 20)
  | 484 => .C_LDSP (6, r 21)
  | 486 => .C_LDSP (7, r 22)
  | 488 => .C_LDSP (8, r 23)
  | 490 => .C_LDSP (9, r 24)
  | 492 => .C_ADDI16SP (8)
  | 494 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8932 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89b6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_698c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e89e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_854a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_08b0 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4341 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_1ab2f463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005508b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0008c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0066d713 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4805 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e81733 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405587b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_18e7e763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9716 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03f6f793 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e2fb63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005508b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0008c883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_07a2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0117e7b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_b7f5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e21c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0621 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00135313 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4391 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fa731de3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6a66 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6546 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_94aa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_14fa6c63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_14b2fa63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005903b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0003c683 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_14068363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_48d1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_14d8e063 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405588b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01068593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_12b8ea63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9596 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9916 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0684b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_10088b63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_70f0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d84b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0117f363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_87c6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_64d8 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0c04b803 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00fa7963 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_53fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00760463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0f461d63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8652 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a0e5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06f77563 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0ef86763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_53fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00760463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0ee61263 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_863a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0484b883 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_63c1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0078e8b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0514b423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06848513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_53fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06780963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a04b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01153023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a84b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01153423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0b04b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01153823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0b84b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01153c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0c04b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03153023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0c84b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03153423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0d04b883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03153823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_010a0d63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a03d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00f87e63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_53fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00760463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_07061f63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8642 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00ea1e63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_58fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d14b023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a08d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06ea0063 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_050a0e63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_53fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00780363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a8b9 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0a048513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e114 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00053423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00053823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00053c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03453023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4281 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005903b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0003c883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005503b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01138023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fed2e7e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9936 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02050513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4281 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_46c1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005903b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0003c883 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005503b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01138023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fed2e7e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_ecfc s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f0f0 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4881 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a021 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_48a9 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_48a5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0119b023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00b9b423 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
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
    exact decode_6109 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.FrameNewCid.RISCV64
