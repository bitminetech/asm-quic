import Proofs.QuicOnLossTimerRISCV64Decode

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnLossTimer.Registered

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
  | 22 => .C_MV (r 22, r 10)
  | 24 => .C_LD (0, cr 3, cr 1)
  | 26 => .C_ADD (r 9, r 22)
  | 28 => .C_LI (-1, r 19)
  | 30 => .C_LI (0, r 20)
  | 32 => .C_LI (0, r 18)
  | 34 => .C_MV (r 11, r 18)
  | 36 => .C_SDSP (16, r 11)
  | 38 => .C_ADDI4SPN (cr 2, 32)
  | 40 => .C_ADDI4SPN (cr 3, 34)
  | 42 => .JAL (-5402, r 1)
  | 46 => .C_LDSP (17, r 10)
  | 48 => .C_ADD (r 10, r 9)
  | 50 => .LOAD (56, r 10, r 5, false, 8)
  | 54 => .BTYPE (8, r 19, r 5, .BGEU)
  | 58 => .C_MV (r 19, r 5)
  | 60 => .C_MV (r 20, r 18)
  | 62 => .C_ADDI (1, r 18)
  | 64 => .C_LI (3, r 5)
  | 66 => .BTYPE (-32, r 5, r 18, .BLTU)
  | 70 => .C_LI (-1, r 5)
  | 72 => .BTYPE (50, r 5, r 19, .BEQ)
  | 76 => .RTYPE (r 22, r 9, r 5, .SUB)
  | 80 => .C_SDSP (14, r 5)
  | 82 => .C_SDSP (15, r 20)
  | 84 => .C_MV (r 10, r 22)
  | 86 => .C_ADDI4SPN (cr 3, 28)
  | 88 => .JAL (-1176, r 1)
  | 92 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 96 => .LOAD (145, r 31, r 11, false, 8)
  | 100 => .ITYPE (153, r 31, r 10, .ADDI)
  | 104 => .C_ADD (r 11, r 22)
  | 106 => .JAL (-2970, r 1)
  | 110 => .C_MV (r 10, r 9)
  | 112 => .ITYPE (208, r 22, r 11, .ADDI)
  | 116 => .JAL (-468, r 1)
  | 120 => .C_J (122)
  | 122 => .C_LI (-1, r 20)
  | 124 => .C_LI (0, r 18)
  | 126 => .C_MV (r 11, r 18)
  | 128 => .C_SDSP (16, r 11)
  | 130 => .C_ADDI4SPN (cr 2, 32)
  | 132 => .C_ADDI4SPN (cr 3, 34)
  | 134 => .JAL (-5494, r 1)
  | 138 => .C_LDSP (17, r 10)
  | 140 => .C_ADD (r 10, r 9)
  | 142 => .C_MV (r 21, r 10)
  | 144 => .LOAD (488, r 21, r 5, false, 8)
  | 148 => .BTYPE (70, r 0, r 5, .BEQ)
  | 152 => .C_LI (2, r 6)
  | 154 => .BTYPE (16, r 6, r 18, .BNE)
  | 158 => .LOAD (72, r 9, r 5, false, 8)
  | 162 => .ITYPE (8, r 5, r 5, .ANDI)
  | 166 => .BTYPE (52, r 0, r 5, .BEQ)
  | 170 => .C_MV (r 10, r 9)
  | 172 => .C_MV (r 11, r 18)
  | 174 => .C_SDSP (14, r 11)
  | 176 => .C_ADDI4SPN (cr 3, 28)
  | 178 => .C_ADDI4SPN (cr 4, 30)
  | 180 => .JAL (-5140, r 1)
  | 184 => .C_BNEZ (3, cr 2)
  | 186 => .C_LDSP (15, r 10)
  | 188 => .C_J (2)
  | 190 => .C_LI (-1, r 10)
  | 192 => .LOAD (64, r 21, r 5, false, 8)
  | 196 => .C_ADD (r 5, r 10)
  | 198 => .BTYPE (10, r 10, r 5, .BLTU)
  | 202 => .C_LI (-1, r 6)
  | 204 => .BTYPE (6, r 6, r 5, .BNE)
  | 208 => .C_LI (-2, r 5)
  | 210 => .BTYPE (8, r 19, r 5, .BGEU)
  | 214 => .C_MV (r 19, r 5)
  | 216 => .C_MV (r 20, r 18)
  | 218 => .C_ADDI (1, r 18)
  | 220 => .C_LI (3, r 5)
  | 222 => .BTYPE (-96, r 5, r 18, .BLTU)
  | 226 => .C_LI (-1, r 5)
  | 228 => .BTYPE (44, r 5, r 20, .BNE)
  | 232 => .C_LI (0, r 20)
  | 234 => .C_LI (1, r 11)
  | 236 => .C_SDSP (16, r 11)
  | 238 => .C_ADDI4SPN (cr 2, 32)
  | 240 => .C_ADDI4SPN (cr 3, 34)
  | 242 => .JAL (-5602, r 1)
  | 246 => .C_LDSP (17, r 10)
  | 248 => .C_ADD (r 10, r 9)
  | 250 => .LOAD (0, r 10, r 5, false, 8)
  | 254 => .ITYPE (2, r 5, r 6, .ANDI)
  | 258 => .BTYPE (14, r 0, r 6, .BEQ)
  | 262 => .ITYPE (4, r 5, r 6, .ANDI)
  | 266 => .BTYPE (6, r 0, r 6, .BNE)
  | 270 => .C_LI (1, r 20)
  | 272 => .C_MV (r 11, r 20)
  | 274 => .C_SDSP (16, r 11)
  | 276 => .C_ADDI4SPN (cr 2, 32)
  | 278 => .C_ADDI4SPN (cr 3, 34)
  | 280 => .JAL (-5640, r 1)
  | 284 => .C_LDSP (17, r 10)
  | 286 => .C_ADD (r 10, r 9)
  | 288 => .C_MV (r 21, r 10)
  | 290 => .LOAD (0, r 21, r 5, false, 8)
  | 294 => .ITYPE (8, r 5, r 5, .ORI)
  | 298 => .STORE (0, r 5, r 21, 8)
  | 302 => .C_LI (2, r 6)
  | 304 => .BTYPE (28, r 6, r 20, .BEQ)
  | 308 => .RTYPE (r 22, r 9, r 5, .SUB)
  | 312 => .C_SDSP (14, r 5)
  | 314 => .C_SDSP (15, r 20)
  | 316 => .C_MV (r 10, r 22)
  | 318 => .C_ADDI4SPN (cr 3, 28)
  | 320 => .C_ADDI4SPN (cr 4, 32)
  | 322 => .JAL (78, r 1)
  | 326 => .C_LDSP (16, r 5)
  | 328 => .STORE (384, r 5, r 21, 8)
  | 332 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 336 => .LOAD (249, r 31, r 5, false, 8)
  | 340 => .C_ADDI (1, r 5)
  | 342 => .BTYPE (12, r 0, r 5, .BEQ)
  | 346 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 350 => .STORE (249, r 5, r 31, 8)
  | 354 => .C_MV (r 10, r 9)
  | 356 => .ITYPE (208, r 22, r 11, .ADDI)
  | 360 => .JAL (-712, r 1)
  | 364 => .C_LDSP (0, r 1)
  | 366 => .C_LDSP (1, r 8)
  | 368 => .C_LDSP (2, r 9)
  | 370 => .C_LDSP (3, r 18)
  | 372 => .C_LDSP (4, r 19)
  | 374 => .C_LDSP (5, r 20)
  | 376 => .C_LDSP (6, r 21)
  | 378 => .C_LDSP (7, r 22)
  | 380 => .C_LDSP (8, r 23)
  | 382 => .C_LDSP (9, r 24)
  | 384 => .C_ADDI16SP (9)
  | 386 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_8b2a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6184 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_94da s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_59fd s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4a01 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4901 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0108 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_ae7fe0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_03853283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0132f463 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8996 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8a4a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0905 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_428d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fe5960e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_02598963 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_416482b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcd2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_855a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_b69ff0ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_091fb583 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_099f8513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_95da s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_c66ff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d0b0593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_e2dff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a8d5 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_5a7d s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4901 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0108 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_a8bfe0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8aaa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_1e8ab283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04028363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4309 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00691863 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0484b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0082f293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02028a63 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85ca s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f8ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_bedfe0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_e119 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_7566 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_a011 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_557d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_040ab283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92aa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00a2e563 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_537d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00629363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52f9 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0132f463 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8996 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8a4a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0905 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_428d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fa5960e3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_52fd s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_025a1663 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4a01 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_4585 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0108 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_a1ffe0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00053283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0022f313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00030763 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0042f313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00031363 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4a05 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_85d2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_e12e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0108 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_012c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_9f9fe0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_652a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_9526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8aaa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_000ab283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0082e293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005ab023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_4309 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_006a0e63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_416482b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f896 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_fcd2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_855a s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0110 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_04e000ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_628a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_185ab023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0f9fb283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00028663 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff48f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0e5fbca3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d0b0593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_d39ff0ef s landing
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
    exact decode_6149 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnLossTimer.RISCV64
