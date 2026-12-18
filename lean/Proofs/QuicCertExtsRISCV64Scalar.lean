import Proofs.QuicCertExtsRISCV64Decode

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.CertExts.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .ITYPE (-1376, r 2, r 2, .ADDI)
  | 4 => .C_SDSP (0, r 1)
  | 6 => .C_SDSP (1, r 8)
  | 8 => .C_SDSP (2, r 9)
  | 10 => .C_SDSP (3, r 18)
  | 12 => .C_SDSP (4, r 19)
  | 14 => .C_SDSP (5, r 20)
  | 16 => .C_SDSP (6, r 21)
  | 18 => .C_SDSP (7, r 22)
  | 20 => .C_SDSP (8, r 23)
  | 22 => .C_SDSP (9, r 24)
  | 24 => .C_SDSP (10, r 25)
  | 26 => .C_SDSP (11, r 26)
  | 28 => .C_SDSP (12, r 27)
  | 30 => .C_MV (r 9, r 10)
  | 32 => .C_MV (r 21, r 12)
  | 34 => .LOAD (0, r 11, r 19, false, 8)
  | 38 => .LOAD (8, r 11, r 18, false, 8)
  | 42 => .C_SDSP (19, r 18)
  | 44 => .C_SDSP (20, r 0)
  | 46 => .C_SDSP (21, r 0)
  | 48 => .C_ADD (r 19, r 18)
  | 50 => .ITYPE (208, r 2, r 22, .ADDI)
  | 54 => .RTYPE (r 18, r 19, r 5, .SUB)
  | 58 => .C_SDSP (14, r 5)
  | 60 => .C_SDSP (15, r 18)
  | 62 => .C_MV (r 10, r 9)
  | 64 => .C_ADDI4SPN (cr 3, 28)
  | 66 => .C_ADDI4SPN (cr 4, 32)
  | 68 => .JAL (-2724, r 1)
  | 72 => .BTYPE (490, r 0, r 10, .BNE)
  | 76 => .C_LDSP (16, r 13)
  | 78 => .C_LDSP (17, r 14)
  | 80 => .C_LDSP (18, r 15)
  | 82 => .C_ADD (r 14, r 18)
  | 84 => .C_ADD (r 15, r 18)
  | 86 => .ITYPE (48, r 0, r 5, .ADDI)
  | 90 => .BTYPE (472, r 5, r 13, .BNE)
  | 94 => .BTYPE (468, r 19, r 15, .BNE)
  | 98 => .C_MV (r 18, r 14)
  | 100 => .BTYPE (452, r 19, r 18, .BEQ)
  | 104 => .RTYPE (r 18, r 19, r 5, .SUB)
  | 108 => .C_SDSP (14, r 5)
  | 110 => .C_SDSP (15, r 18)
  | 112 => .C_MV (r 10, r 9)
  | 114 => .C_ADDI4SPN (cr 3, 28)
  | 116 => .C_ADDI4SPN (cr 4, 32)
  | 118 => .JAL (-2774, r 1)
  | 122 => .BTYPE (440, r 0, r 10, .BNE)
  | 126 => .C_LDSP (16, r 13)
  | 128 => .C_LDSP (17, r 14)
  | 130 => .C_LDSP (18, r 15)
  | 132 => .C_ADD (r 14, r 18)
  | 134 => .C_ADD (r 15, r 18)
  | 136 => .ITYPE (48, r 0, r 5, .ADDI)
  | 140 => .BTYPE (422, r 5, r 13, .BNE)
  | 144 => .C_MV (r 20, r 15)
  | 146 => .C_MV (r 18, r 14)
  | 148 => .RTYPE (r 18, r 20, r 5, .SUB)
  | 152 => .C_SDSP (14, r 5)
  | 154 => .C_SDSP (15, r 18)
  | 156 => .C_MV (r 10, r 9)
  | 158 => .C_ADDI4SPN (cr 3, 28)
  | 160 => .C_ADDI4SPN (cr 4, 32)
  | 162 => .JAL (-2818, r 1)
  | 166 => .BTYPE (396, r 0, r 10, .BNE)
  | 170 => .C_LDSP (16, r 13)
  | 172 => .C_LDSP (17, r 14)
  | 174 => .C_LDSP (18, r 15)
  | 176 => .C_ADD (r 14, r 18)
  | 178 => .C_ADD (r 15, r 18)
  | 180 => .C_LI (6, r 5)
  | 182 => .BTYPE (380, r 5, r 13, .BNE)
  | 186 => .C_MV (r 23, r 14)
  | 188 => .RTYPE (r 14, r 15, r 24, .SUB)
  | 192 => .BTYPE (370, r 0, r 24, .BEQ)
  | 196 => .C_MV (r 18, r 15)
  | 198 => .C_MV (r 5, r 23)
  | 200 => .C_LI (0, r 6)
  | 202 => .C_LI (0, r 26)
  | 204 => .RTYPE (r 5, r 9, r 7, .ADD)
  | 208 => .LOAD (0, r 7, r 7, true, 1)
  | 212 => .BTYPE (12, r 0, r 6, .BNE)
  | 216 => .ITYPE (128, r 0, r 28, .ADDI)
  | 220 => .BTYPE (342, r 28, r 7, .BEQ)
  | 224 => .C_SLLI (8, r 26)
  | 226 => .RTYPE (r 7, r 26, r 26, .OR)
  | 230 => .ITYPE (128, r 7, r 6, .ANDI)
  | 234 => .C_ADDI (1, r 5)
  | 236 => .BTYPE (-32, r 18, r 5, .BLTU)
  | 240 => .BTYPE (322, r 0, r 6, .BNE)
  | 244 => .ITYPE (208, r 2, r 5, .ADDI)
  | 248 => .BTYPE (54, r 22, r 5, .BEQ)
  | 252 => .LOAD (0, r 5, r 6, true, 2)
  | 256 => .LOAD (2, r 5, r 7, true, 2)
  | 260 => .C_ADDI (4, r 5)
  | 262 => .BTYPE (-14, r 24, r 7, .BNE)
  | 266 => .C_ADD (r 6, r 9)
  | 268 => .RTYPE (r 23, r 9, r 7, .ADD)
  | 272 => .C_LI (0, r 28)
  | 274 => .RTYPE (r 28, r 6, r 29, .ADD)
  | 278 => .RTYPE (r 28, r 7, r 30, .ADD)
  | 282 => .LOAD (0, r 29, r 29, true, 1)
  | 286 => .LOAD (0, r 30, r 30, true, 1)
  | 290 => .BTYPE (-42, r 30, r 29, .BNE)
  | 294 => .C_ADDI (1, r 28)
  | 296 => .BTYPE (-22, r 24, r 28, .BLTU)
  | 300 => .C_J (131)
  | 302 => .C_LI (0, r 25)
  | 304 => .RTYPE (r 18, r 20, r 5, .SUB)
  | 308 => .C_SDSP (14, r 5)
  | 310 => .C_SDSP (15, r 18)
  | 312 => .C_MV (r 10, r 9)
  | 314 => .C_ADDI4SPN (cr 3, 28)
  | 316 => .C_ADDI4SPN (cr 4, 32)
  | 318 => .JAL (-2974, r 1)
  | 322 => .C_BNEZ (120, cr 2)
  | 324 => .C_LDSP (16, r 13)
  | 326 => .C_LDSP (17, r 14)
  | 328 => .C_LDSP (18, r 15)
  | 330 => .C_ADD (r 14, r 18)
  | 332 => .C_ADD (r 15, r 18)
  | 334 => .C_LI (1, r 5)
  | 336 => .BTYPE (62, r 5, r 13, .BNE)
  | 340 => .RTYPE (r 14, r 15, r 6, .SUB)
  | 344 => .BTYPE (218, r 5, r 6, .BNE)
  | 348 => .RTYPE (r 14, r 9, r 6, .ADD)
  | 352 => .LOAD (0, r 6, r 6, true, 1)
  | 356 => .ITYPE (255, r 0, r 5, .ADDI)
  | 360 => .BTYPE (202, r 5, r 6, .BNE)
  | 364 => .C_LI (1, r 25)
  | 366 => .C_MV (r 18, r 15)
  | 368 => .RTYPE (r 18, r 20, r 5, .SUB)
  | 372 => .C_SDSP (14, r 5)
  | 374 => .C_SDSP (15, r 18)
  | 376 => .C_MV (r 10, r 9)
  | 378 => .C_ADDI4SPN (cr 3, 28)
  | 380 => .C_ADDI4SPN (cr 4, 32)
  | 382 => .JAL (-3038, r 1)
  | 386 => .C_BNEZ (88, cr 2)
  | 388 => .C_LDSP (16, r 13)
  | 390 => .C_LDSP (17, r 14)
  | 392 => .C_LDSP (18, r 15)
  | 394 => .C_ADD (r 14, r 18)
  | 396 => .C_ADD (r 15, r 18)
  | 398 => .C_LI (4, r 5)
  | 400 => .BTYPE (162, r 5, r 13, .BNE)
  | 404 => .BTYPE (158, r 20, r 15, .BNE)
  | 408 => .STORE (0, r 23, r 22, 2)
  | 412 => .STORE (2, r 24, r 22, 2)
  | 416 => .C_ADDI (4, r 22)
  | 418 => .C_LI (10, r 5)
  | 420 => .BTYPE (70, r 5, r 24, .BNE)
  | 424 => .UTYPE (33281, r 5, .LUI)
  | 428 => .ITYPE (-995, r 5, r 5, .ADDI)
  | 432 => .C_SLLI (12, r 5)
  | 434 => .ITYPE (301, r 5, r 5, .ADDI)
  | 438 => .C_SLLI (17, r 5)
  | 440 => .ITYPE (257, r 5, r 5, .ADDI)
  | 444 => .BTYPE (46, r 5, r 26, .BNE)
  | 448 => .RTYPE (r 23, r 9, r 5, .ADD)
  | 452 => .LOAD (0, r 5, r 6, true, 1)
  | 456 => .ITYPE (43, r 0, r 7, .ADDI)
  | 460 => .BTYPE (30, r 7, r 6, .BNE)
  | 464 => .LOAD (1, r 5, r 6, true, 1)
  | 468 => .C_LI (6, r 7)
  | 470 => .BTYPE (20, r 7, r 6, .BNE)
  | 474 => .C_LDSP (19, r 5)
  | 476 => .RTYPE (r 5, r 14, r 14, .SUB)
  | 480 => .RTYPE (r 5, r 15, r 15, .SUB)
  | 484 => .C_SDSP (20, r 14)
  | 486 => .C_SDSP (21, r 15)
  | 488 => .C_J (30)
  | 490 => .BTYPE (58, r 0, r 25, .BEQ)
  | 494 => .C_LI (3, r 5)
  | 496 => .BTYPE (66, r 5, r 24, .BNE)
  | 500 => .RTYPE (r 23, r 9, r 5, .ADD)
  | 504 => .LOAD (0, r 5, r 6, true, 1)
  | 508 => .LOAD (1, r 5, r 7, true, 1)
  | 512 => .LOAD (2, r 5, r 28, true, 1)
  | 516 => .STORE (176, r 6, r 2, 1)
  | 520 => .STORE (177, r 7, r 2, 1)
  | 524 => .STORE (178, r 28, r 2, 1)
  | 528 => .C_SDSP (23, r 24)
  | 530 => .C_ADDI4SPN (cr 2, 44)
  | 532 => .C_ADDI4SPN (cr 3, 46)
  | 534 => .C_ADDI4SPN (cr 4, 48)
  | 536 => .JAL (-616, r 1)
  | 540 => .C_BNEZ (11, cr 2)
  | 542 => .C_LDSP (24, r 5)
  | 544 => .BTYPE (18, r 0, r 5, .BEQ)
  | 548 => .C_MV (r 18, r 20)
  | 550 => .C_J (-225)
  | 552 => .C_LDSP (20, r 14)
  | 554 => .C_LDSP (21, r 15)
  | 556 => .C_BEQZ (3, cr 6)
  | 558 => .C_LI (1, r 13)
  | 560 => .C_J (4)
  | 562 => .C_LI (0, r 13)
  | 564 => .C_LI (0, r 14)
  | 566 => .C_LI (0, r 15)
  | 568 => .STORE (0, r 13, r 21, 8)
  | 572 => .STORE (8, r 14, r 21, 8)
  | 576 => .STORE (16, r 15, r 21, 8)
  | 580 => .C_LI (0, r 10)
  | 582 => .C_LDSP (0, r 1)
  | 584 => .C_LDSP (1, r 8)
  | 586 => .C_LDSP (2, r 9)
  | 588 => .C_LDSP (3, r 18)
  | 590 => .C_LDSP (4, r 19)
  | 592 => .C_LDSP (5, r 20)
  | 594 => .C_LDSP (6, r 21)
  | 596 => .C_LDSP (7, r 22)
  | 598 => .C_LDSP (8, r 23)
  | 600 => .C_LDSP (9, r 24)
  | 602 => .C_LDSP (10, r 25)
  | 604 => .C_LDSP (11, r 26)
  | 606 => .C_LDSP (12, r 27)
  | 608 => .ITYPE (1376, r 2, r 2, .ADDI)
  | 612 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_neg (by decide +kernel)]
    exact decode_aa010113 s landing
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
    exact decode_8ab2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b983 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b903 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_ed4a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f102 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f502 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_99ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d010b13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_412982b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d5cff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1e051563 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_668a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_672a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_67ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_974a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_97ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03000293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1c569c63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1d379a63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_893a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_1d390263 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_412982b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d2aff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1a051c63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_668a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_672a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_67ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_974a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_97ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03000293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1a569363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a3e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_893a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_412a02b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_cfeff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_18051663 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_668a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_672a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_67ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_974a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_97ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4299 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_16569e63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8bba s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_40e78c33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_160c0963 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_893e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_82de s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4301 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4d01 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005483b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0003c383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00031663 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_08000e13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_15c38b63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0d22 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_007d6d33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0803f313 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ff22e0e3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_14031163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0d010293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03628b63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0002d303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0022d383 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0291 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ff8399e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9326 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_017483b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4e01 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01c30eb3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01c38f33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000ece83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000f4f03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_fdee9be3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0e05 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ff8e65e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a219 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4c81 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_412a02b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c62ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e965 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_668a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_672a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_67ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_974a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_97ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02569f63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_40e78333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0c531d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00e48333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00034303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0ff00293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0c531563 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4c85 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_893e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_412a02b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c22ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e945 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_668a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_672a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_67ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_974a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_97ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4291 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0a569163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_09479f63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_017b1023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_018b1123 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0b11 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_42a9 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_045c1363 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_082012b7 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_c1d28293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_02b2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_12d28293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_02c6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_10128293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025d1763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_017482b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0002c303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02b00393 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00731f63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0012c303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4399 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00731a63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_62ea s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_40570733 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405787b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f13a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f53e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a835 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_020c8d63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_428d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_045c1163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_017482b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0002c303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0012c383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0022ce03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a610823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a7108a3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0bc10923 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_fd62 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1908 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_192c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0190 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d99ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e919 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_628e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00028963 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8952 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bd3d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_770a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_77aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_c319 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4685 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a021 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4681 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4701 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4781 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00dab023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00eab423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00fab823 s landing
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
  · rw [if_neg (by decide +kernel)]
    exact decode_56010113 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.CertExts.RISCV64
