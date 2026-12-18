import Proofs.QuicOnStreamWriteRISCV64Decode

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnStreamWrite.Registered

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
  | 22 => .C_MV (r 9, r 11)
  | 24 => .C_MV (r 21, r 10)
  | 26 => .ITYPE (16, r 10, r 11, .ADDI)
  | 30 => .C_MV (r 10, r 9)
  | 32 => .C_ADDI4SPN (cr 4, 20)
  | 34 => .JAL (-38786, r 1)
  | 38 => .C_LDSP (10, r 10)
  | 40 => .C_BEQZ (88, cr 2)
  | 42 => .RTYPE (r 10, r 9, r 18, .ADD)
  | 46 => .LOAD (48, r 18, r 5, false, 8)
  | 50 => .C_LUI (1, r 31)
  | 52 => .ITYPE (-2032, r 31, r 31, .ADDI)
  | 56 => .RTYPE (r 31, r 5, r 5, .AND)
  | 60 => .BTYPE (156, r 0, r 5, .BNE)
  | 64 => .LOAD (24, r 21, r 22, false, 8)
  | 68 => .BTYPE (148, r 0, r 22, .BEQ)
  | 72 => .LOAD (96, r 18, r 5, false, 8)
  | 76 => .C_LI (-1, r 6)
  | 78 => .SHIFTIOP (2, r 6, r 6, .SRLI)
  | 82 => .RTYPE (r 5, r 6, r 6, .SUB)
  | 86 => .BTYPE (116, r 22, r 6, .BLTU)
  | 90 => .LOAD (88, r 18, r 6, false, 8)
  | 94 => .RTYPE (r 6, r 5, r 5, .SUB)
  | 98 => .C_ADD (r 5, r 22)
  | 100 => .LOAD (144, r 9, r 6, false, 8)
  | 104 => .BTYPE (98, r 5, r 6, .BLTU)
  | 108 => .ITYPE (16, r 22, r 10, .ADDI)
  | 112 => .C_SDSP (12, r 10)
  | 114 => .C_MV (r 10, r 9)
  | 116 => .C_ADDI4SPN (cr 3, 24)
  | 118 => .C_ADDI4SPN (cr 4, 26)
  | 120 => .JAL (-39944, r 1)
  | 124 => .C_LDSP (13, r 10)
  | 126 => .C_BEQZ (38, cr 2)
  | 128 => .C_MV (r 19, r 10)
  | 130 => .RTYPE (r 19, r 9, r 20, .ADD)
  | 134 => .STORE (0, r 0, r 20, 8)
  | 138 => .STORE (8, r 22, r 20, 8)
  | 142 => .ITYPE (16, r 20, r 10, .ADDI)
  | 146 => .ITYPE (32, r 21, r 11, .ADDI)
  | 150 => .C_SDSP (12, r 22)
  | 152 => .C_ADDI4SPN (cr 4, 24)
  | 154 => .JAL (-40138, r 1)
  | 158 => .LOAD (80, r 18, r 5, false, 8)
  | 162 => .BTYPE (12, r 0, r 5, .BEQ)
  | 166 => .C_ADD (r 5, r 9)
  | 168 => .STORE (0, r 19, r 5, 8)
  | 172 => .C_J (7)
  | 174 => .STORE (72, r 19, r 18, 8)
  | 178 => .LOAD (96, r 18, r 5, false, 8)
  | 182 => .STORE (88, r 5, r 18, 8)
  | 186 => .STORE (80, r 19, r 18, 8)
  | 190 => .LOAD (96, r 18, r 5, false, 8)
  | 194 => .C_ADD (r 5, r 22)
  | 196 => .STORE (96, r 5, r 18, 8)
  | 200 => .C_J (8)
  | 202 => .C_MV (r 10, r 9)
  | 204 => .C_ADDI4SPN (cr 3, 20)
  | 206 => .C_ADDI4SPN (cr 4, 22)
  | 208 => .STORE (0, r 0, r 12, 8)
  | 212 => .JAL (236, r 1)
  | 216 => .C_LI (0, r 10)
  | 218 => .C_LDSP (0, r 1)
  | 220 => .C_LDSP (1, r 8)
  | 222 => .C_LDSP (2, r 9)
  | 224 => .C_LDSP (3, r 18)
  | 226 => .C_LDSP (4, r 19)
  | 228 => .C_LDSP (5, r 20)
  | 230 => .C_LDSP (6, r 21)
  | 232 => .C_LDSP (7, r 22)
  | 234 => .C_LDSP (8, r 23)
  | 236 => .C_LDSP (9, r 24)
  | 238 => .C_ADDI16SP (7)
  | 240 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_84ae s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8aaa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01050593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_87ff60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6546 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_c945 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00a48933 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03093283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_6f85 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_810f8f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01f2f2b3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_08029e63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_018abb03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_080b0a63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06093283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_537d s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00235313 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_40530333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_07636a63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_05893303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_406282b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92da s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0904b303 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06536163 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_010b0513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f0aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_108c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_10b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_bf8f60ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_7526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_c531 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_89aa s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_01348a33 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_000a3023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_016a3423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_010a0513 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_020a8593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_f0da s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1090 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_b36f60ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_05093283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00028663 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92a6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0132b023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a039 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_05393423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06093283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04593c23 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_05393823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_06093283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92da s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_06593023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_a801 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8526 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_088c s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_08b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00063023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0ec000ef s landing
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
    exact decode_6165 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.OnStreamWrite.RISCV64
