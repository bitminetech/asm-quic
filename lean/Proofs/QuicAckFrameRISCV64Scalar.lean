import Proofs.QuicAckFrameRISCV64Decode

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.AckFrame.Registered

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
  | 22 => .C_MV (r 9, r 12)
  | 24 => .C_MV (r 18, r 11)
  | 26 => .ITYPE (80, r 10, r 19, .ADDI)
  | 30 => .C_MV (r 20, r 13)
  | 32 => .LOAD (0, r 11, r 5, false, 8)
  | 36 => .ITYPE (1184, r 0, r 6, .ADDI)
  | 40 => .RTYPE (r 5, r 6, r 6, .SUB)
  | 44 => .ITYPE (40, r 0, r 7, .ADDI)
  | 48 => .BTYPE (566, r 7, r 6, .BLTU)
  | 52 => .LOAD (72, r 10, r 21, false, 8)
  | 56 => .C_ADDI (-1, r 21)
  | 58 => .C_ADDI (-32, r 6)
  | 60 => .SHIFTIOP (4, r 6, r 6, .SRLI)
  | 64 => .BTYPE (6, r 21, r 6, .BGEU)
  | 68 => .C_MV (r 21, r 6)
  | 70 => .RTYPE (r 5, r 9, r 10, .ADD)
  | 74 => .C_LI (2, r 6)
  | 76 => .STORE (0, r 6, r 10, 1)
  | 80 => .C_ADDI (1, r 10)
  | 82 => .LOAD (8, r 19, r 11, false, 8)
  | 86 => .C_SDSP (14, r 11)
  | 88 => .C_LI (8, r 12)
  | 90 => .C_SDSP (15, r 12)
  | 92 => .C_SDSP (18, r 10)
  | 94 => .C_ADDI4SPN (cr 2, 28)
  | 96 => .C_ADDI4SPN (cr 3, 30)
  | 98 => .C_ADDI4SPN (cr 4, 32)
  | 100 => .JAL (-54452, r 1)
  | 104 => .C_BEQZ (2, cr 2)
  | 106 => .C_EBREAK ()
  | 108 => .C_LDSP (18, r 10)
  | 110 => .C_ADDI4SPN (cr 3, 34)
  | 112 => .C_LDSP (16, r 12)
  | 114 => .RTYPE (r 11, r 10, r 13, .OR)
  | 118 => .C_ANDI (7, cr 5)
  | 120 => .C_BNEZ (10, cr 5)
  | 122 => .C_LI (8, r 14)
  | 124 => .BTYPE (16, r 14, r 12, .BLTU)
  | 128 => .C_LD (0, cr 3, cr 7)
  | 130 => .C_SD (0, cr 2, cr 7)
  | 132 => .C_ADDI (8, r 10)
  | 134 => .C_ADDI (8, r 11)
  | 136 => .C_ADDI (-8, r 12)
  | 138 => .C_J (-7)
  | 140 => .C_BEQZ (9, cr 4)
  | 142 => .LOAD (0, r 11, r 15, true, 1)
  | 146 => .STORE (0, r 15, r 10, 1)
  | 150 => .C_ADDI (1, r 10)
  | 152 => .C_ADDI (1, r 11)
  | 154 => .C_ADDI (-1, r 12)
  | 156 => .C_J (-8)
  | 158 => .C_LI (0, r 11)
  | 160 => .LOAD (16, r 18, r 5, false, 8)
  | 164 => .C_LI (2, r 6)
  | 166 => .BTYPE (36, r 6, r 5, .BNE)
  | 170 => .LOAD (8, r 18, r 5, false, 8)
  | 174 => .LOAD (4048, r 19, r 6, false, 8)
  | 178 => .RTYPE (r 6, r 5, r 11, .SUB)
  | 182 => .BTYPE (6, r 6, r 5, .BGEU)
  | 186 => .C_LI (0, r 11)
  | 188 => .C_SRLI (3, cr 3)
  | 190 => .UTYPE (262144, r 5, .LUI)
  | 194 => .C_ADDI (-1, r 5)
  | 196 => .BTYPE (6, r 11, r 5, .BGEU)
  | 200 => .C_MV (r 11, r 5)
  | 202 => .C_SDSP (14, r 11)
  | 204 => .C_LI (8, r 12)
  | 206 => .C_SDSP (15, r 12)
  | 208 => .C_SDSP (18, r 10)
  | 210 => .C_ADDI4SPN (cr 2, 28)
  | 212 => .C_ADDI4SPN (cr 3, 30)
  | 214 => .C_ADDI4SPN (cr 4, 32)
  | 216 => .JAL (-54568, r 1)
  | 220 => .C_BEQZ (2, cr 2)
  | 222 => .C_EBREAK ()
  | 224 => .C_LDSP (18, r 10)
  | 226 => .C_ADDI4SPN (cr 3, 34)
  | 228 => .C_LDSP (16, r 12)
  | 230 => .RTYPE (r 11, r 10, r 13, .OR)
  | 234 => .C_ANDI (7, cr 5)
  | 236 => .C_BNEZ (10, cr 5)
  | 238 => .C_LI (8, r 14)
  | 240 => .BTYPE (16, r 14, r 12, .BLTU)
  | 244 => .C_LD (0, cr 3, cr 7)
  | 246 => .C_SD (0, cr 2, cr 7)
  | 248 => .C_ADDI (8, r 10)
  | 250 => .C_ADDI (8, r 11)
  | 252 => .C_ADDI (-8, r 12)
  | 254 => .C_J (-7)
  | 256 => .C_BEQZ (9, cr 4)
  | 258 => .LOAD (0, r 11, r 15, true, 1)
  | 262 => .STORE (0, r 15, r 10, 1)
  | 266 => .C_ADDI (1, r 10)
  | 268 => .C_ADDI (1, r 11)
  | 270 => .C_ADDI (-1, r 12)
  | 272 => .C_J (-8)
  | 274 => .C_MV (r 11, r 21)
  | 276 => .C_SDSP (14, r 11)
  | 278 => .C_LI (8, r 12)
  | 280 => .C_SDSP (15, r 12)
  | 282 => .C_SDSP (18, r 10)
  | 284 => .C_ADDI4SPN (cr 2, 28)
  | 286 => .C_ADDI4SPN (cr 3, 30)
  | 288 => .C_ADDI4SPN (cr 4, 32)
  | 290 => .JAL (-54642, r 1)
  | 294 => .C_BEQZ (2, cr 2)
  | 296 => .C_EBREAK ()
  | 298 => .C_LDSP (18, r 10)
  | 300 => .C_ADDI4SPN (cr 3, 34)
  | 302 => .C_LDSP (16, r 12)
  | 304 => .RTYPE (r 11, r 10, r 13, .OR)
  | 308 => .C_ANDI (7, cr 5)
  | 310 => .C_BNEZ (10, cr 5)
  | 312 => .C_LI (8, r 14)
  | 314 => .BTYPE (16, r 14, r 12, .BLTU)
  | 318 => .C_LD (0, cr 3, cr 7)
  | 320 => .C_SD (0, cr 2, cr 7)
  | 322 => .C_ADDI (8, r 10)
  | 324 => .C_ADDI (8, r 11)
  | 326 => .C_ADDI (-8, r 12)
  | 328 => .C_J (-7)
  | 330 => .C_BEQZ (9, cr 4)
  | 332 => .LOAD (0, r 11, r 15, true, 1)
  | 336 => .STORE (0, r 15, r 10, 1)
  | 340 => .C_ADDI (1, r 10)
  | 342 => .C_ADDI (1, r 11)
  | 344 => .C_ADDI (-1, r 12)
  | 346 => .C_J (-8)
  | 348 => .LOAD (0, r 19, r 5, false, 8)
  | 352 => .LOAD (8, r 19, r 6, false, 8)
  | 356 => .RTYPE (r 5, r 6, r 11, .SUB)
  | 360 => .C_SDSP (14, r 11)
  | 362 => .C_LI (8, r 12)
  | 364 => .C_SDSP (15, r 12)
  | 366 => .C_SDSP (18, r 10)
  | 368 => .C_ADDI4SPN (cr 2, 28)
  | 370 => .C_ADDI4SPN (cr 3, 30)
  | 372 => .C_ADDI4SPN (cr 4, 32)
  | 374 => .JAL (-54726, r 1)
  | 378 => .C_BEQZ (2, cr 2)
  | 380 => .C_EBREAK ()
  | 382 => .C_LDSP (18, r 10)
  | 384 => .C_ADDI4SPN (cr 3, 34)
  | 386 => .C_LDSP (16, r 12)
  | 388 => .RTYPE (r 11, r 10, r 13, .OR)
  | 392 => .C_ANDI (7, cr 5)
  | 394 => .C_BNEZ (10, cr 5)
  | 396 => .C_LI (8, r 14)
  | 398 => .BTYPE (16, r 14, r 12, .BLTU)
  | 402 => .C_LD (0, cr 3, cr 7)
  | 404 => .C_SD (0, cr 2, cr 7)
  | 406 => .C_ADDI (8, r 10)
  | 408 => .C_ADDI (8, r 11)
  | 410 => .C_ADDI (-8, r 12)
  | 412 => .C_J (-7)
  | 414 => .C_BEQZ (9, cr 4)
  | 416 => .LOAD (0, r 11, r 15, true, 1)
  | 420 => .STORE (0, r 15, r 10, 1)
  | 424 => .C_ADDI (1, r 10)
  | 426 => .C_ADDI (1, r 11)
  | 428 => .C_ADDI (-1, r 12)
  | 430 => .C_J (-8)
  | 432 => .BTYPE (178, r 0, r 21, .BEQ)
  | 436 => .LOAD (0, r 19, r 5, false, 8)
  | 440 => .C_ADDI (16, r 19)
  | 442 => .LOAD (0, r 19, r 6, false, 8)
  | 446 => .LOAD (8, r 19, r 7, false, 8)
  | 450 => .RTYPE (r 7, r 5, r 11, .SUB)
  | 454 => .C_ADDI (-2, r 11)
  | 456 => .RTYPE (r 6, r 7, r 22, .SUB)
  | 460 => .C_SDSP (14, r 11)
  | 462 => .C_LI (8, r 12)
  | 464 => .C_SDSP (15, r 12)
  | 466 => .C_SDSP (18, r 10)
  | 468 => .C_ADDI4SPN (cr 2, 28)
  | 470 => .C_ADDI4SPN (cr 3, 30)
  | 472 => .C_ADDI4SPN (cr 4, 32)
  | 474 => .JAL (-54826, r 1)
  | 478 => .C_BEQZ (2, cr 2)
  | 480 => .C_EBREAK ()
  | 482 => .C_LDSP (18, r 10)
  | 484 => .C_ADDI4SPN (cr 3, 34)
  | 486 => .C_LDSP (16, r 12)
  | 488 => .RTYPE (r 11, r 10, r 13, .OR)
  | 492 => .C_ANDI (7, cr 5)
  | 494 => .C_BNEZ (10, cr 5)
  | 496 => .C_LI (8, r 14)
  | 498 => .BTYPE (16, r 14, r 12, .BLTU)
  | 502 => .C_LD (0, cr 3, cr 7)
  | 504 => .C_SD (0, cr 2, cr 7)
  | 506 => .C_ADDI (8, r 10)
  | 508 => .C_ADDI (8, r 11)
  | 510 => .C_ADDI (-8, r 12)
  | 512 => .C_J (-7)
  | 514 => .C_BEQZ (9, cr 4)
  | 516 => .LOAD (0, r 11, r 15, true, 1)
  | 520 => .STORE (0, r 15, r 10, 1)
  | 524 => .C_ADDI (1, r 10)
  | 526 => .C_ADDI (1, r 11)
  | 528 => .C_ADDI (-1, r 12)
  | 530 => .C_J (-8)
  | 532 => .C_MV (r 11, r 22)
  | 534 => .C_SDSP (14, r 11)
  | 536 => .C_LI (8, r 12)
  | 538 => .C_SDSP (15, r 12)
  | 540 => .C_SDSP (18, r 10)
  | 542 => .C_ADDI4SPN (cr 2, 28)
  | 544 => .C_ADDI4SPN (cr 3, 30)
  | 546 => .C_ADDI4SPN (cr 4, 32)
  | 548 => .JAL (-54900, r 1)
  | 552 => .C_BEQZ (2, cr 2)
  | 554 => .C_EBREAK ()
  | 556 => .C_LDSP (18, r 10)
  | 558 => .C_ADDI4SPN (cr 3, 34)
  | 560 => .C_LDSP (16, r 12)
  | 562 => .RTYPE (r 11, r 10, r 13, .OR)
  | 566 => .C_ANDI (7, cr 5)
  | 568 => .C_BNEZ (10, cr 5)
  | 570 => .C_LI (8, r 14)
  | 572 => .BTYPE (16, r 14, r 12, .BLTU)
  | 576 => .C_LD (0, cr 3, cr 7)
  | 578 => .C_SD (0, cr 2, cr 7)
  | 580 => .C_ADDI (8, r 10)
  | 582 => .C_ADDI (8, r 11)
  | 584 => .C_ADDI (-8, r 12)
  | 586 => .C_J (-7)
  | 588 => .C_BEQZ (9, cr 4)
  | 590 => .LOAD (0, r 11, r 15, true, 1)
  | 594 => .STORE (0, r 15, r 10, 1)
  | 598 => .C_ADDI (1, r 10)
  | 600 => .C_ADDI (1, r 11)
  | 602 => .C_ADDI (-1, r 12)
  | 604 => .C_J (-8)
  | 606 => .C_ADDI (-1, r 21)
  | 608 => .C_J (-88)
  | 610 => .C_SUB (cr 2, cr 1)
  | 612 => .C_J (2)
  | 614 => .C_LI (0, r 10)
  | 616 => .STORE (0, r 10, r 20, 8)
  | 620 => .C_LI (0, r 10)
  | 622 => .C_LDSP (0, r 1)
  | 624 => .C_LDSP (1, r 8)
  | 626 => .C_LDSP (2, r 9)
  | 628 => .C_LDSP (3, r 18)
  | 630 => .C_LDSP (4, r 19)
  | 632 => .C_LDSP (5, r 20)
  | 634 => .C_LDSP (6, r 21)
  | 636 => .C_LDSP (7, r 22)
  | 638 => .C_LDSP (8, r 23)
  | 640 => .C_LDSP (9, r 24)
  | 642 => .C_ADDI16SP (10)
  | 644 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84b2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_892e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_05050993 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a36 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_4a000313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_40530333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02800393 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_22736b63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04853a83 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_1afd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1301 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00435313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01537363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00548533 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4309 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00650023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b583 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_b4df20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4581 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01093283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4309 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02629263 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00893283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_fd09b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_406285b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0062f363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4581 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_818d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_400002b7 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_12fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b2f363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8596 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ad9f20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85d6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_a8ff20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405305b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_a3bf20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0a0a8963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_09c1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0009b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0089b383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_407285b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_15f9 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_40638b33 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_9d7f20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85da s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e92a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_98df20ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_654a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_660a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00b566b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8a9d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ea91 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4721 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00e66863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_619c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e11c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0521 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_05a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1661 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfcd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c783 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00f50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bfc5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1afd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_bf81 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8d05 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00aa3023 s landing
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
    exact decode_610d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.AckFrame.RISCV64
