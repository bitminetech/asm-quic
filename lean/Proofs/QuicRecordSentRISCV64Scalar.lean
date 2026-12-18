import Proofs.QuicRecordSentRISCV64Decode

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RecordSent.Registered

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
  | 22 => .C_SDSP (10, r 25)
  | 24 => .C_SDSP (11, r 26)
  | 26 => .C_SDSP (12, r 27)
  | 28 => .C_MV (r 9, r 10)
  | 30 => .C_MV (r 18, r 11)
  | 32 => .LOAD (0, r 18, r 5, false, 8)
  | 36 => .RTYPE (r 5, r 9, r 19, .ADD)
  | 40 => .C_MV (r 10, r 19)
  | 42 => .C_LUI (1, r 11)
  | 44 => .ITYPE (2216, r 11, r 11, .ADDI)
  | 48 => .C_ADD (r 11, r 19)
  | 50 => .C_ADDI4SPN (cr 4, 28)
  | 52 => .JAL (-100, r 1)
  | 56 => .C_LDSP (14, r 5)
  | 58 => .RTYPE (r 5, r 9, r 6, .ADD)
  | 62 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 66 => .LOAD (169, r 31, r 5, false, 8)
  | 70 => .C_ADDI (1, r 5)
  | 72 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 76 => .STORE (169, r 5, r 31, 8)
  | 80 => .LOAD (8, r 18, r 5, false, 8)
  | 84 => .STORE (0, r 5, r 6, 8)
  | 88 => .LOAD (208, r 9, r 5, false, 8)
  | 92 => .STORE (8, r 5, r 6, 8)
  | 96 => .LOAD (24, r 18, r 20, false, 8)
  | 100 => .LOAD (32, r 18, r 7, false, 8)
  | 104 => .LOAD (16, r 18, r 28, false, 8)
  | 108 => .LOAD (40, r 18, r 29, false, 8)
  | 112 => .SHIFTIOP (8, r 7, r 5, .SLLI)
  | 116 => .C_ADD (r 5, r 20)
  | 118 => .C_ADDI (1, r 5)
  | 120 => .C_SLLI (8, r 5)
  | 122 => .C_ADD (r 5, r 28)
  | 124 => .C_SLLI (16, r 5)
  | 126 => .C_ADD (r 5, r 29)
  | 128 => .STORE (16, r 5, r 6, 8)
  | 132 => .ITYPE (24, r 6, r 10, .ADDI)
  | 136 => .ITYPE (48, r 18, r 11, .ADDI)
  | 140 => .SHIFTIOP (4, r 7, r 5, .SLLI)
  | 144 => .C_SDSP (15, r 5)
  | 146 => .C_ADDI4SPN (cr 4, 30)
  | 148 => .JAL (-35172, r 1)
  | 152 => .ITYPE (4, r 20, r 5, .ANDI)
  | 156 => .BTYPE (26, r 0, r 5, .BEQ)
  | 160 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 164 => .LOAD (177, r 31, r 5, false, 8)
  | 168 => .LOAD (40, r 18, r 6, false, 8)
  | 172 => .C_ADD (r 5, r 6)
  | 174 => .ITYPE (2047, r 19, r 31, .ADDI)
  | 178 => .STORE (177, r 5, r 31, 8)
  | 182 => .ITYPE (2, r 20, r 5, .ANDI)
  | 186 => .BTYPE (48, r 0, r 5, .BEQ)
  | 190 => .ITYPE (16, r 18, r 10, .ADDI)
  | 194 => .C_ADDI4SPN (cr 3, 28)
  | 196 => .JAL (-2116, r 1)
  | 200 => .C_LDSP (14, r 5)
  | 202 => .RTYPE (r 5, r 19, r 6, .ADD)
  | 206 => .LOAD (488, r 6, r 5, false, 8)
  | 210 => .C_ADDI (1, r 5)
  | 212 => .STORE (488, r 5, r 6, 8)
  | 216 => .LOAD (208, r 9, r 5, false, 8)
  | 220 => .STORE (64, r 5, r 6, 8)
  | 224 => .C_MV (r 10, r 19)
  | 226 => .ITYPE (208, r 9, r 11, .ADDI)
  | 230 => .JAL (2858, r 1)
  | 234 => .C_LI (0, r 10)
  | 236 => .C_LDSP (0, r 1)
  | 238 => .C_LDSP (1, r 8)
  | 240 => .C_LDSP (2, r 9)
  | 242 => .C_LDSP (3, r 18)
  | 244 => .C_LDSP (4, r 19)
  | 246 => .C_LDSP (5, r 20)
  | 248 => .C_LDSP (6, r 21)
  | 250 => .C_LDSP (7, r 22)
  | 252 => .C_LDSP (8, r 23)
  | 254 => .C_LDSP (9, r 24)
  | 256 => .C_LDSP (10, r 25)
  | 258 => .C_LDSP (11, r 26)
  | 260 => .C_LDSP (12, r 27)
  | 262 => .C_ADDI16SP (8)
  | 264 => .C_JR (r 1)
  | _ => .C_JR (r 1)

def decodeAt (off : Nat) :=
  if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
  else encdec_backwards (imageWord off)

theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt off).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact decode_e8e6 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_ecea s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_f0ee s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_84aa s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_892e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00093283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_005489b3 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_854e s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_6585 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_8a858593 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_95ce s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_1890 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_f9dff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_72c6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00548333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a9fb283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a5fb4a3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00893283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00533023 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0d04b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00533423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01893a03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02093383 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01093e03 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02893e83 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00839293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_92d2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_02a2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_92f2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_02c2 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_92f6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00533823 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01830513 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_03090593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00439293 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_fc96 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_18b0 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_e9cf70ef s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_004a7293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_00028d63 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0b1fb283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02893303 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_929a s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_7ff98f93 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0a5fb8a3 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_002a7293 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_02028863 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_01090513 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_188c s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_fbcff0ef s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_72c6 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_00598333 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_1e833283 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_0285 s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_1e533423 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_0d04b283 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_04533023 s landing
  · rw [if_pos (by decide +kernel)]
    exact decode_854e s compressed
  · rw [if_neg (by decide +kernel)]
    exact decode_0d048593 s landing
  · rw [if_neg (by decide +kernel)]
    exact decode_32b000ef s landing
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
    exact decode_6109 s compressed
  · rw [if_pos (by decide +kernel)]
    exact decode_8082 s compressed

end Quic.RecordSent.RISCV64
