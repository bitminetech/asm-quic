import Expected.QuicRecordGoneRISCV64Image
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.RecordGone.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def imageWord (off : Nat) : BitVec 32 := halfword (off+2) ++ halfword off
def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4
abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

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
  | 22 => .C_SDSP (10, r 25)
  | 24 => .C_SDSP (11, r 26)
  | 26 => .C_SDSP (12, r 27)
  | 28 => .C_MV (r 25, r 10)
  | 30 => .C_LD (0, cr 3, cr 1)
  | 32 => .LOAD (8, r 11, r 18, false, 8)
  | 36 => .LOAD (16, r 11, r 19, false, 8)
  | 40 => .C_ADD (r 9, r 25)
  | 42 => .C_ADD (r 18, r 25)
  | 44 => .LOAD (16, r 18, r 20, false, 8)
  | 48 => .UTYPE (1044480, r 5, .LUI)
  | 52 => .C_ADDI (-1, r 5)
  | 54 => .RTYPE (r 5, r 20, r 5, .AND)
  | 58 => .STORE (16, r 5, r 18, 8)
  | 62 => .SHIFTIOP (24, r 20, r 21, .SRLI)
  | 66 => .ITYPE (4, r 21, r 10, .ANDI)
  | 70 => .C_BEQZ (18, cr 2)
  | 72 => .SHIFTIOP (48, r 20, r 5, .SLLI)
  | 76 => .SHIFTIOP (48, r 5, r 5, .SRLI)
  | 80 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 84 => .LOAD (177, r 31, r 7, false, 8)
  | 88 => .RTYPE (r 5, r 7, r 28, .SUB)
  | 92 => .BTYPE (6, r 5, r 7, .BGEU)
  | 96 => .C_LI (0, r 28)
  | 98 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 102 => .STORE (177, r 28, r 31, 8)
  | 106 => .ITYPE (2, r 21, r 10, .ANDI)
  | 110 => .C_BEQZ (21, cr 2)
  | 112 => .SHIFTIOP (16, r 20, r 11, .SRLI)
  | 116 => .ITYPE (255, r 11, r 11, .ANDI)
  | 120 => .C_SDSP (14, r 11)
  | 122 => .C_ADDI4SPN (cr 2, 28)
  | 124 => .C_ADDI4SPN (cr 3, 30)
  | 126 => .JAL (-2382, r 1)
  | 130 => .C_LDSP (15, r 10)
  | 132 => .C_ADD (r 10, r 9)
  | 134 => .LOAD (488, r 10, r 5, false, 8)
  | 138 => .ITYPE (-1, r 5, r 6, .ADDI)
  | 142 => .BTYPE (6, r 0, r 5, .BNE)
  | 146 => .C_LI (0, r 6)
  | 148 => .STORE (488, r 6, r 10, 8)
  | 152 => .LOAD (20, r 18, r 22, true, 1)
  | 156 => .ITYPE (24, r 18, r 23, .ADDI)
  | 160 => .BTYPE (46, r 0, r 22, .BEQ)
  | 164 => .RTYPE (r 25, r 23, r 5, .SUB)
  | 168 => .C_SDSP (14, r 5)
  | 170 => .C_MV (r 10, r 25)
  | 172 => .C_ADDI4SPN (cr 3, 28)
  | 174 => .BTYPE (10, r 0, r 19, .BEQ)
  | 178 => .JAL (366, r 1)
  | 182 => .C_J (9)
  | 184 => .RTYPE (r 25, r 9, r 12, .SUB)
  | 188 => .C_SD (1, cr 3, cr 4)
  | 190 => .LOAD (18, r 18, r 12, true, 1)
  | 194 => .C_SD (2, cr 3, cr 4)
  | 196 => .JAL (508, r 1)
  | 200 => .C_ADDI (16, r 23)
  | 202 => .C_ADDI (-1, r 22)
  | 204 => .C_J (-22)
  | 206 => .C_LI (0, r 10)
  | 208 => .C_LDSP (0, r 1)
  | 210 => .C_LDSP (1, r 8)
  | 212 => .C_LDSP (2, r 9)
  | 214 => .C_LDSP (3, r 18)
  | 216 => .C_LDSP (4, r 19)
  | 218 => .C_LDSP (5, r 20)
  | 220 => .C_LDSP (6, r 21)
  | 222 => .C_LDSP (7, r 22)
  | 224 => .C_LDSP (8, r 23)
  | 226 => .C_LDSP (9, r 24)
  | 228 => .C_LDSP (10, r 25)
  | 230 => .C_LDSP (11, r 26)
  | 232 => .C_LDSP (12, r 27)
  | 234 => .C_ADDI16SP 9
  | 236 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.RecordGone.RISCV64
