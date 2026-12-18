import Proofs.QuicDerTimeRISCV64Decode

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.DerTime.Registered

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def imageWord (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-11)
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
  | 28 => .C_MV (r 22, r 12)
  | 30 => .LOAD (0, r 11, r 21, false, 8)
  | 34 => .LOAD (8, r 11, r 5, false, 8)
  | 38 => .LOAD (16, r 11, r 6, false, 8)
  | 42 => .RTYPE (r 5, r 10, r 9, .ADD)
  | 46 => .RTYPE (r 5, r 6, r 6, .SUB)
  | 50 => .C_LI (23, r 5)
  | 52 => .BTYPE (20, r 5, r 21, .BEQ)
  | 56 => .C_LI (24, r 5)
  | 58 => .BTYPE (382, r 5, r 21, .BNE)
  | 62 => .C_LI (15, r 5)
  | 64 => .BTYPE (376, r 5, r 6, .BNE)
  | 68 => .C_LI (4, r 18)
  | 70 => .C_J (5)
  | 72 => .C_LI (13, r 5)
  | 74 => .BTYPE (366, r 5, r 6, .BNE)
  | 78 => .C_LI (2, r 18)
  | 80 => .RTYPE (r 6, r 9, r 5, .ADD)
  | 84 => .LOAD (4095, r 5, r 5, true, 1)
  | 88 => .ITYPE (90, r 0, r 6, .ADDI)
  | 92 => .BTYPE (348, r 6, r 5, .BNE)
  | 96 => .ITYPE (128, r 2, r 19, .ADDI)
  | 100 => .ITYPE (176, r 2, r 20, .ADDI)
  | 104 => .LOAD (0, r 9, r 5, true, 1)
  | 108 => .STORE (120, r 5, r 2, 1)
  | 112 => .LOAD (1, r 9, r 5, true, 1)
  | 116 => .STORE (121, r 5, r 2, 1)
  | 120 => .C_LI (4, r 5)
  | 122 => .BTYPE (20, r 5, r 18, .BNE)
  | 126 => .LOAD (2, r 9, r 5, true, 1)
  | 130 => .STORE (122, r 5, r 2, 1)
  | 134 => .LOAD (3, r 9, r 5, true, 1)
  | 138 => .STORE (123, r 5, r 2, 1)
  | 142 => .C_SDSP (14, r 18)
  | 144 => .C_ADDI4SPN (cr 2, 30)
  | 146 => .C_ADDI4SPN (cr 3, 28)
  | 148 => .C_MV (r 12, r 19)
  | 150 => .JAL (-198, r 1)
  | 154 => .C_ADD (r 9, r 18)
  | 156 => .C_LI (2, r 18)
  | 158 => .C_ADDI (8, r 19)
  | 160 => .BTYPE (-56, r 20, r 19, .BNE)
  | 164 => .C_LDSP (16, r 18)
  | 166 => .C_LI (-1, r 5)
  | 168 => .BTYPE (272, r 5, r 18, .BEQ)
  | 172 => .C_LI (23, r 5)
  | 174 => .BTYPE (20, r 5, r 21, .BNE)
  | 178 => .ITYPE (50, r 0, r 5, .ADDI)
  | 182 => .BTYPE (8, r 5, r 18, .BGEU)
  | 186 => .ITYPE (100, r 18, r 18, .ADDI)
  | 190 => .ITYPE (1900, r 18, r 18, .ADDI)
  | 194 => .BTYPE (246, r 0, r 18, .BEQ)
  | 198 => .C_LDSP (17, r 19)
  | 200 => .C_LDSP (18, r 20)
  | 202 => .ITYPE (4095, r 19, r 5, .ADDI)
  | 206 => .C_LI (11, r 6)
  | 208 => .BTYPE (232, r 5, r 6, .BLTU)
  | 212 => .BTYPE (228, r 0, r 20, .BEQ)
  | 216 => .C_LI (2, r 5)
  | 218 => .BTYPE (20, r 5, r 19, .BEQ)
  | 222 => .SHIFTIOP (3, r 19, r 5, .SRLI)
  | 226 => .RTYPE (r 19, r 5, r 5, .XOR)
  | 230 => .ITYPE (1, r 5, r 5, .ANDI)
  | 234 => .C_ADDI (30, r 5)
  | 236 => .C_J (15)
  | 238 => .ITYPE (100, r 0, r 5, .ADDI)
  | 242 => .REM (r 5, r 18, r 6, true)
  | 246 => .C_MV (r 7, r 18)
  | 248 => .BTYPE (8, r 0, r 6, .BNE)
  | 252 => .DIV (r 5, r 18, r 7, true)
  | 256 => .ITYPE (3, r 7, r 7, .ANDI)
  | 260 => .ITYPE (1, r 7, r 5, .SLTIU)
  | 264 => .C_ADDI (28, r 5)
  | 266 => .BTYPE (174, r 20, r 5, .BLTU)
  | 270 => .C_LDSP (19, r 5)
  | 272 => .C_LDSP (20, r 6)
  | 274 => .C_LDSP (21, r 7)
  | 276 => .C_LI (23, r 28)
  | 278 => .BTYPE (162, r 5, r 28, .BLTU)
  | 282 => .ITYPE (59, r 0, r 28, .ADDI)
  | 286 => .BTYPE (154, r 6, r 28, .BLTU)
  | 290 => .BTYPE (150, r 7, r 28, .BLTU)
  | 294 => .C_LUI (1, r 28)
  | 296 => .ITYPE (3600, r 28, r 28, .ADDI)
  | 300 => .MUL (r 28, r 5, r 21, mulLow)
  | 304 => .ITYPE (60, r 0, r 28, .ADDI)
  | 308 => .MUL (r 28, r 6, r 6, mulLow)
  | 312 => .C_ADD (r 21, r 6)
  | 314 => .C_ADD (r 21, r 7)
  | 316 => .C_LI (2, r 5)
  | 318 => .BTYPE (6, r 19, r 5, .BLTU)
  | 322 => .C_ADDI (-1, r 18)
  | 324 => .ITYPE (400, r 0, r 5, .ADDI)
  | 328 => .DIV (r 5, r 18, r 6, true)
  | 332 => .MUL (r 5, r 6, r 7, mulLow)
  | 336 => .RTYPE (r 7, r 18, r 7, .SUB)
  | 340 => .ITYPE (9, r 19, r 28, .ADDI)
  | 344 => .C_LI (12, r 5)
  | 346 => .REM (r 5, r 28, r 28, true)
  | 350 => .ITYPE (153, r 0, r 5, .ADDI)
  | 354 => .MUL (r 5, r 28, r 28, mulLow)
  | 358 => .C_ADDI (2, r 28)
  | 360 => .C_LI (5, r 5)
  | 362 => .DIV (r 5, r 28, r 28, true)
  | 366 => .C_ADD (r 28, r 20)
  | 368 => .C_ADDI (-1, r 28)
  | 370 => .ITYPE (365, r 0, r 5, .ADDI)
  | 374 => .MUL (r 5, r 7, r 29, mulLow)
  | 378 => .SHIFTIOP (2, r 7, r 30, .SRLI)
  | 382 => .C_ADD (r 29, r 30)
  | 384 => .ITYPE (100, r 0, r 5, .ADDI)
  | 388 => .DIV (r 5, r 7, r 30, true)
  | 392 => .RTYPE (r 30, r 29, r 29, .SUB)
  | 396 => .C_ADD (r 29, r 28)
  | 398 => .UTYPE (36, r 5, .LUI)
  | 402 => .ITYPE (2737, r 5, r 5, .ADDI)
  | 406 => .MUL (r 5, r 6, r 30, mulLow)
  | 410 => .C_ADD (r 30, r 29)
  | 412 => .UTYPE (176, r 5, .LUI)
  | 416 => .ITYPE (2668, r 5, r 5, .ADDI)
  | 420 => .RTYPE (r 5, r 30, r 30, .SUB)
  | 424 => .C_LUI (21, r 5)
  | 426 => .ITYPE (384, r 5, r 5, .ADDI)
  | 430 => .MUL (r 5, r 30, r 10, mulLow)
  | 434 => .C_ADD (r 10, r 21)
  | 436 => .C_LI (1, r 5)
  | 438 => .C_J (3)
  | 440 => .C_LI (0, r 5)
  | 442 => .C_LI (0, r 10)
  | 444 => .STORE (0, r 5, r 22, 8)
  | 448 => .STORE (8, r 10, r 22, 8)
  | 452 => .C_LI (0, r 10)
  | 454 => .C_LDSP (0, r 1)
  | 456 => .C_LDSP (1, r 8)
  | 458 => .C_LDSP (2, r 9)
  | 460 => .C_LDSP (3, r 18)
  | 462 => .C_LDSP (4, r 19)
  | 464 => .C_LDSP (5, r 20)
  | 466 => .C_LDSP (6, r 21)
  | 468 => .C_LDSP (7, r 22)
  | 470 => .C_LDSP (8, r 23)
  | 472 => .C_LDSP (9, r 24)
  | 474 => .C_LDSP (10, r 25)
  | 476 => .C_LDSP (11, r 26)
  | 478 => .C_LDSP (12, r 27)
  | 480 => .C_ADDI16SP (11)
  | 482 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold decodeAt
  · rw [if_pos (by decide +kernel)]
    exact decode_7171 s compressed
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
    exact decode_8b32 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005ba83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0085b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0105b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005504b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_40530333 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42dd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005a8a63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42e1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_165a9f63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42bd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_16531c63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4911 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a029 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_42b5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_16531763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4909 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_006482b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_fff2c283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_05a00313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_14629e63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_08010993 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0b010a13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0004c283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06510c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0014c283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06510ca3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4291 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00591a63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0024c283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06510d23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0034c283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06510da3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18a8 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_864e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f3bff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_94ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4909 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_09a1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fd4994e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_690a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_10590863 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42dd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005a9a63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03200293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00597463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06490913 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_76c90913 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0e090b63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_69aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6a4a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fff98293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_432d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0e536463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0e0a0263 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4289 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00598a63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0039d293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0132c2b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0012f293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_02f9 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a839 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06400293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02597333 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_83ca s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00031463 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025953b3 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_0033f393 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0013b293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_02f1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0b42e763 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_62ea s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_730a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_73aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4e5d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0a5e6163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03b00e13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_086e6d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_087e6b63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6e05 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_e10e0e13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03c28ab3 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_03c00e13 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03c30333 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_9a9a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9a9e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4289 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0132e363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_197d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_19000293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02595333 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_025303b3 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_407903b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00998e13 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42b1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_025e7e33 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_09900293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025e0e33 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_0e09 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4295 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_025e5e33 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_9e52 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1e7d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_16d00293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02538eb3 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_0023df13 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9efa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06400293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0253df33 s landing mul zmmul
  · rw [if_neg (by decide +kernel)]
    exact decode_41ee8eb3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_9ef2 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_000242b7 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_ab128293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02530f33 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_9f76 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_000b02b7 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_a6c28293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_405f0f33 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_62d5 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_18028293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_025f0533 s landing mul zmmul
  · rw [if_pos (by decide +kernel)]
    exact decode_9556 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a019 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4281 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4501 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005b3023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00ab3423 s landing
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
    exact decode_614d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.DerTime.RISCV64
