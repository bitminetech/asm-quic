import Expected.QuicRefLostRISCV64Image
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.RefLost.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def imageWord (off : Nat) : BitVec 32 := halfword (off+2) ++ halfword off
def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4
abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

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
  | 22 => .C_MV (r 9, r 10)
  | 24 => .C_LD (0, cr 3, cr 0)
  | 26 => .C_ADD (r 8, r 9)
  | 28 => .LOAD (8, r 11, r 18, false, 8)
  | 32 => .C_ADD (r 18, r 9)
  | 34 => .LOAD (0, r 8, r 5, true, 1)
  | 38 => .C_LI (0, r 19)
  | 40 => .C_LI (2, r 6)
  | 42 => .BTYPE (134, r 6, r 5, .BEQ)
  | 46 => .C_LI (1, r 6)
  | 48 => .BTYPE (54, r 6, r 5, .BNE)
  | 52 => .ITYPE (16, r 11, r 10, .ADDI)
  | 56 => .C_ADDI4SPN (cr 3, 20)
  | 58 => .JAL (-3018, r 1)
  | 62 => .C_LDSP (10, r 10)
  | 64 => .C_ADD (r 10, r 18)
  | 66 => .LOAD (0, r 10, r 5, false, 8)
  | 70 => .ITYPE (4, r 5, r 5, .ANDI)
  | 74 => .BTYPE (172, r 0, r 5, .BNE)
  | 78 => .LOAD (8, r 8, r 5, false, 8)
  | 82 => .C_SLLI (16, r 5)
  | 84 => .SHIFTIOP (16, r 5, r 5, .SRLI)
  | 88 => .LOAD (384, r 10, r 6, false, 8)
  | 92 => .BTYPE (154, r 6, r 5, .BGEU)
  | 96 => .STORE (384, r 5, r 10, 8)
  | 100 => .C_J 73
  | 102 => .ITYPE (128, r 0, r 6, .ADDI)
  | 106 => .C_LI (3, r 7)
  | 108 => .BTYPE (126, r 7, r 5, .BEQ)
  | 112 => .ITYPE (256, r 0, r 6, .ADDI)
  | 116 => .C_LI (5, r 7)
  | 118 => .BTYPE (116, r 7, r 5, .BEQ)
  | 122 => .ITYPE (64, r 0, r 6, .ADDI)
  | 126 => .C_LI (6, r 7)
  | 128 => .BTYPE (106, r 7, r 5, .BEQ)
  | 132 => .C_LI (9, r 7)
  | 134 => .BTYPE (14, r 7, r 5, .BNE)
  | 138 => .LOAD (8, r 8, r 6, false, 8)
  | 142 => .STORE (224, r 6, r 18, 8)
  | 146 => .C_J 50
  | 148 => .C_LUI (1, r 19)
  | 150 => .C_LI (4, r 28)
  | 152 => .BTYPE (24, r 28, r 5, .BEQ)
  | 156 => .ITYPE (512, r 0, r 19, .ADDI)
  | 160 => .C_LI (7, r 28)
  | 162 => .BTYPE (14, r 28, r 5, .BEQ)
  | 166 => .ITYPE (1024, r 0, r 19, .ADDI)
  | 170 => .C_LI (8, r 28)
  | 172 => .BTYPE (74, r 28, r 5, .BNE)
  | 176 => .C_ADDI4SPN (cr 4, 20)
  | 178 => .JAL (126, r 1)
  | 182 => .C_LDSP (10, r 10)
  | 184 => .C_BEQZ (31, cr 2)
  | 186 => .C_ADD (r 10, r 9)
  | 188 => .BTYPE (36, r 0, r 19, .BNE)
  | 192 => .C_LD (1, cr 0, cr 3)
  | 194 => .C_SLLI (16, r 11)
  | 196 => .C_SRLI (16, cr 3)
  | 198 => .LOAD (14, r 8, r 12, true, 2)
  | 202 => .C_ADD (r 12, r 11)
  | 204 => .LOAD (1, r 8, r 13, true, 1)
  | 208 => .C_ANDI (1, cr 5)
  | 210 => .C_SDSP (10, r 11)
  | 212 => .C_SDSP (11, r 12)
  | 214 => .C_SDSP (12, r 13)
  | 216 => .C_ADDI4SPN (cr 3, 20)
  | 218 => .JAL (4902, r 1)
  | 222 => .C_J 12
  | 224 => .C_LD (6, cr 2, cr 6)
  | 226 => .RTYPE (r 19, r 14, r 14, .OR)
  | 230 => .C_SD (6, cr 2, cr 6)
  | 232 => .C_J 7
  | 234 => .LOAD (72, r 18, r 14, false, 8)
  | 238 => .RTYPE (r 6, r 14, r 14, .OR)
  | 242 => .STORE (72, r 14, r 18, 8)
  | 246 => .C_LI (0, r 10)
  | 248 => .C_LDSP (0, r 1)
  | 250 => .C_LDSP (1, r 8)
  | 252 => .C_LDSP (2, r 9)
  | 254 => .C_LDSP (3, r 18)
  | 256 => .C_LDSP (4, r 19)
  | 258 => .C_LDSP (5, r 20)
  | 260 => .C_LDSP (6, r 21)
  | 262 => .C_LDSP (7, r 22)
  | 264 => .C_LDSP (8, r 23)
  | 266 => .C_LDSP (9, r 24)
  | 268 => .C_ADDI16SP 7
  | 270 => .C_JR (r 1)
  | _ => .C_JR (r 1)

private theorem decode_register (bits : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards bits).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb bits 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
      else encdec_backwards (imageWord off)).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.RefLost.RISCV64
