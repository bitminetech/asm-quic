import Proofs.QuicTPWriteRISCV64Decode

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TPWrite.Registered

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
  | 22 => .C_MV (r 8, r 10)
  | 24 => .C_MV (r 9, r 11)
  | 26 => .C_MV (r 18, r 12)
  | 28 => .ITYPE (8, r 12, r 10, .ADDI)
  | 32 => .C_LI (17, r 5)
  | 34 => .C_SDSP (16, r 5)
  | 36 => .C_LI (1, r 11)
  | 38 => .C_LD (10, cr 0, cr 4)
  | 40 => .C_SDSP (17, r 10)
  | 42 => .C_SDSP (14, r 11)
  | 44 => .C_SDSP (15, r 12)
  | 46 => .C_ADDI4SPN (cr 2, 28)
  | 48 => .C_ADDI4SPN (cr 3, 30)
  | 50 => .C_ADDI4SPN (cr 4, 32)
  | 52 => .C_ADDI4SPN (cr 5, 36)
  | 54 => .JAL (-422, r 1)
  | 58 => .C_BEQZ (2, cr 2)
  | 60 => .C_EBREAK ()
  | 62 => .C_LDSP (17, r 10)
  | 64 => .C_ADDI4SPN (cr 3, 38)
  | 66 => .C_LDSP (18, r 12)
  | 68 => .C_BEQZ (9, cr 4)
  | 70 => .LOAD (0, r 11, r 13, true, 1)
  | 74 => .STORE (0, r 13, r 10, 1)
  | 78 => .C_ADDI (1, r 11)
  | 80 => .C_ADDI (1, r 10)
  | 82 => .C_ADDI (-1, r 12)
  | 84 => .C_BNEZ (-7, cr 4)
  | 86 => .C_LI (3, r 11)
  | 88 => .ITYPE (1452, r 0, r 12, .ADDI)
  | 92 => .C_SDSP (17, r 10)
  | 94 => .C_SDSP (14, r 11)
  | 96 => .C_SDSP (15, r 12)
  | 98 => .C_ADDI4SPN (cr 2, 28)
  | 100 => .C_ADDI4SPN (cr 3, 30)
  | 102 => .C_ADDI4SPN (cr 4, 32)
  | 104 => .C_ADDI4SPN (cr 5, 36)
  | 106 => .JAL (-474, r 1)
  | 110 => .C_BEQZ (2, cr 2)
  | 112 => .C_EBREAK ()
  | 114 => .C_LDSP (17, r 10)
  | 116 => .C_ADDI4SPN (cr 3, 38)
  | 118 => .C_LDSP (18, r 12)
  | 120 => .C_BEQZ (9, cr 4)
  | 122 => .LOAD (0, r 11, r 13, true, 1)
  | 126 => .STORE (0, r 13, r 10, 1)
  | 130 => .C_ADDI (1, r 11)
  | 132 => .C_ADDI (1, r 10)
  | 134 => .C_ADDI (-1, r 12)
  | 136 => .C_BNEZ (-7, cr 4)
  | 138 => .C_LI (4, r 11)
  | 140 => .C_LD (13, cr 0, cr 4)
  | 142 => .C_SDSP (17, r 10)
  | 144 => .C_SDSP (14, r 11)
  | 146 => .C_SDSP (15, r 12)
  | 148 => .C_ADDI4SPN (cr 2, 28)
  | 150 => .C_ADDI4SPN (cr 3, 30)
  | 152 => .C_ADDI4SPN (cr 4, 32)
  | 154 => .C_ADDI4SPN (cr 5, 36)
  | 156 => .JAL (-524, r 1)
  | 160 => .C_BEQZ (2, cr 2)
  | 162 => .C_EBREAK ()
  | 164 => .C_LDSP (17, r 10)
  | 166 => .C_ADDI4SPN (cr 3, 38)
  | 168 => .C_LDSP (18, r 12)
  | 170 => .C_BEQZ (9, cr 4)
  | 172 => .LOAD (0, r 11, r 13, true, 1)
  | 176 => .STORE (0, r 13, r 10, 1)
  | 180 => .C_ADDI (1, r 11)
  | 182 => .C_ADDI (1, r 10)
  | 184 => .C_ADDI (-1, r 12)
  | 186 => .C_BNEZ (-7, cr 4)
  | 188 => .C_LI (5, r 11)
  | 190 => .C_LD (14, cr 0, cr 4)
  | 192 => .C_SDSP (17, r 10)
  | 194 => .C_SDSP (14, r 11)
  | 196 => .C_SDSP (15, r 12)
  | 198 => .C_ADDI4SPN (cr 2, 28)
  | 200 => .C_ADDI4SPN (cr 3, 30)
  | 202 => .C_ADDI4SPN (cr 4, 32)
  | 204 => .C_ADDI4SPN (cr 5, 36)
  | 206 => .JAL (-574, r 1)
  | 210 => .C_BEQZ (2, cr 2)
  | 212 => .C_EBREAK ()
  | 214 => .C_LDSP (17, r 10)
  | 216 => .C_ADDI4SPN (cr 3, 38)
  | 218 => .C_LDSP (18, r 12)
  | 220 => .C_BEQZ (9, cr 4)
  | 222 => .LOAD (0, r 11, r 13, true, 1)
  | 226 => .STORE (0, r 13, r 10, 1)
  | 230 => .C_ADDI (1, r 11)
  | 232 => .C_ADDI (1, r 10)
  | 234 => .C_ADDI (-1, r 12)
  | 236 => .C_BNEZ (-7, cr 4)
  | 238 => .C_LI (6, r 11)
  | 240 => .C_LD (14, cr 0, cr 4)
  | 242 => .C_SDSP (17, r 10)
  | 244 => .C_SDSP (14, r 11)
  | 246 => .C_SDSP (15, r 12)
  | 248 => .C_ADDI4SPN (cr 2, 28)
  | 250 => .C_ADDI4SPN (cr 3, 30)
  | 252 => .C_ADDI4SPN (cr 4, 32)
  | 254 => .C_ADDI4SPN (cr 5, 36)
  | 256 => .JAL (-624, r 1)
  | 260 => .C_BEQZ (2, cr 2)
  | 262 => .C_EBREAK ()
  | 264 => .C_LDSP (17, r 10)
  | 266 => .C_ADDI4SPN (cr 3, 38)
  | 268 => .C_LDSP (18, r 12)
  | 270 => .C_BEQZ (9, cr 4)
  | 272 => .LOAD (0, r 11, r 13, true, 1)
  | 276 => .STORE (0, r 13, r 10, 1)
  | 280 => .C_ADDI (1, r 11)
  | 282 => .C_ADDI (1, r 10)
  | 284 => .C_ADDI (-1, r 12)
  | 286 => .C_BNEZ (-7, cr 4)
  | 288 => .C_LI (8, r 11)
  | 290 => .C_LD (15, cr 0, cr 4)
  | 292 => .C_SDSP (17, r 10)
  | 294 => .C_SDSP (14, r 11)
  | 296 => .C_SDSP (15, r 12)
  | 298 => .C_ADDI4SPN (cr 2, 28)
  | 300 => .C_ADDI4SPN (cr 3, 30)
  | 302 => .C_ADDI4SPN (cr 4, 32)
  | 304 => .C_ADDI4SPN (cr 5, 36)
  | 306 => .JAL (-674, r 1)
  | 310 => .C_BEQZ (2, cr 2)
  | 312 => .C_EBREAK ()
  | 314 => .C_LDSP (17, r 10)
  | 316 => .C_ADDI4SPN (cr 3, 38)
  | 318 => .C_LDSP (18, r 12)
  | 320 => .C_BEQZ (9, cr 4)
  | 322 => .LOAD (0, r 11, r 13, true, 1)
  | 326 => .STORE (0, r 13, r 10, 1)
  | 330 => .C_ADDI (1, r 11)
  | 332 => .C_ADDI (1, r 10)
  | 334 => .C_ADDI (-1, r 12)
  | 336 => .C_BNEZ (-7, cr 4)
  | 338 => .C_LI (12, r 5)
  | 340 => .STORE (0, r 5, r 10, 1)
  | 344 => .STORE (1, r 0, r 10, 1)
  | 348 => .C_LI (15, r 5)
  | 350 => .STORE (2, r 5, r 10, 1)
  | 354 => .C_LI (8, r 5)
  | 356 => .STORE (3, r 5, r 10, 1)
  | 360 => .C_ADDI (4, r 10)
  | 362 => .ITYPE (96, r 9, r 11, .ADDI)
  | 366 => .C_LI (8, r 12)
  | 368 => .C_BEQZ (9, cr 4)
  | 370 => .LOAD (0, r 11, r 13, true, 1)
  | 374 => .STORE (0, r 13, r 10, 1)
  | 378 => .C_ADDI (1, r 11)
  | 380 => .C_ADDI (1, r 10)
  | 382 => .C_ADDI (-1, r 12)
  | 384 => .C_BNEZ (-7, cr 4)
  | 386 => .LOAD (16, r 9, r 5, false, 8)
  | 390 => .BTYPE (38, r 0, r 5, .BEQ)
  | 394 => .STORE (0, r 0, r 10, 1)
  | 398 => .C_LD (29, cr 1, cr 4)
  | 400 => .STORE (1, r 12, r 10, 1)
  | 404 => .C_ADDI (2, r 10)
  | 406 => .ITYPE (240, r 9, r 11, .ADDI)
  | 410 => .C_BEQZ (9, cr 4)
  | 412 => .LOAD (0, r 11, r 13, true, 1)
  | 416 => .STORE (0, r 13, r 10, 1)
  | 420 => .C_ADDI (1, r 11)
  | 422 => .C_ADDI (1, r 10)
  | 424 => .C_ADDI (-1, r 12)
  | 426 => .C_BNEZ (-7, cr 4)
  | 428 => .RTYPE (r 18, r 10, r 10, .SUB)
  | 432 => .C_ADDI (-8, r 10)
  | 434 => .STORE (0, r 10, r 18, 8)
  | 438 => .C_LI (0, r 10)
  | 440 => .C_LDSP (0, r 1)
  | 442 => .C_LDSP (1, r 8)
  | 444 => .C_LDSP (2, r 9)
  | 446 => .C_LDSP (3, r 18)
  | 448 => .C_LDSP (4, r 19)
  | 450 => .C_LDSP (5, r 20)
  | 452 => .C_LDSP (6, r 21)
  | 454 => .C_LDSP (7, r 22)
  | 456 => .C_LDSP (8, r 23)
  | 458 => .C_LDSP (9, r 24)
  | 460 => .C_ADDI16SP (11)
  | 462 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_842a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_84ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8932 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00860513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42c5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e116 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6830 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_e5bff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_458d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_5ac00613 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_e27ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4591 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7430 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_df5ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4595 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7830 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_dc3ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4599 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7830 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d91ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_45a1 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7c30 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e52a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcb2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1888 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18ac s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0914 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_d5fff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_c111 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9002 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_092c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_664a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_42b1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00550023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000500a3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42bd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00550123 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_42a1 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_005501a3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0511 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06048593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4621 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0104b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02028363 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00050023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_74f0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00c500a3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0509 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0f048593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_ca09 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0005c683 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00d50023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0505 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_167d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fa6d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_41250533 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_1561 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00a93023 s landing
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
    exact decode_614d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.TPWrite.RISCV64
