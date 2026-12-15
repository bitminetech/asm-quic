import Expected.QuicStreamAckedRISCV64Image
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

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
  | 24 => .C_LD (0, cr 3, cr 4)
  | 26 => .C_SDSP (13, r 12)
  | 28 => .RTYPE (r 12, r 9, r 8, .ADD)
  | 32 => .LOAD (8, r 11, r 19, false, 8)
  | 36 => .LOAD (16, r 11, r 20, false, 8)
  | 40 => .C_ADD (r 20, r 19)
  | 42 => .C_LD (3, cr 3, cr 5)
  | 44 => .C_LD (6, cr 0, cr 4)
  | 46 => .C_MV (r 14, r 12)
  | 48 => .C_LI (1, r 31)
  | 50 => .C_SLLI (11, r 31)
  | 52 => .RTYPE (r 31, r 14, r 14, .AND)
  | 56 => .C_BNEZ (61, cr 6)
  | 58 => .C_BEQZ (9, cr 5)
  | 60 => .ITYPE (32, r 12, r 12, .ORI)
  | 64 => .C_SD (6, cr 0, cr 4)
  | 66 => .C_LI (1, r 12)
  | 68 => .C_SLLI (63, r 12)
  | 70 => .C_LD (25, cr 0, cr 6)
  | 72 => .C_OR (cr 6, cr 4)
  | 74 => .C_SD (25, cr 0, cr 6)
  | 76 => .ITYPE (200, r 8, r 10, .ADDI)
  | 80 => .C_SDSP (10, r 19)
  | 82 => .C_SDSP (11, r 20)
  | 84 => .C_LI (6, r 12)
  | 86 => .C_SDSP (12, r 12)
  | 88 => .C_ADDI4SPN (cr 3, 20)
  | 90 => .JAL (502, r 1)
  | 94 => .C_LI (1, r 12)
  | 96 => .BTYPE (74, r 12, r 10, .BNE)
  | 100 => .C_LD (14, cr 0, cr 4)
  | 102 => .BTYPE (14, r 19, r 12, .BLTU)
  | 106 => .BTYPE (64, r 20, r 12, .BGEU)
  | 110 => .STORE (112, r 20, r 8, 8)
  | 114 => .C_J 28
  | 116 => .LOAD (288, r 8, r 12, false, 8)
  | 120 => .BTYPE (26, r 12, r 19, .BGEU)
  | 124 => .C_MV (r 19, r 12)
  | 126 => .LOAD (296, r 8, r 20, false, 8)
  | 130 => .C_LI (5, r 12)
  | 132 => .STORE (200, r 12, r 8, 1)
  | 136 => .ITYPE (200, r 8, r 10, .ADDI)
  | 140 => .C_ADDI4SPN (cr 3, 20)
  | 142 => .JAL (450, r 1)
  | 146 => .C_MV (r 10, r 9)
  | 148 => .C_ADDI4SPN (cr 3, 26)
  | 150 => .JAL (58, r 1)
  | 154 => .C_MV (r 10, r 8)
  | 156 => .C_SDSP (10, r 19)
  | 158 => .C_SDSP (11, r 20)
  | 160 => .C_SDSP (12, r 0)
  | 162 => .C_ADDI4SPN (cr 3, 20)
  | 164 => .JAL (268, r 1)
  | 168 => .C_J 5
  | 170 => .C_MV (r 10, r 9)
  | 172 => .C_ADDI4SPN (cr 3, 26)
  | 174 => .JAL (34, r 1)
  | 178 => .C_LI (0, r 10)
  | 180 => .C_LDSP (0, r 1)
  | 182 => .C_LDSP (1, r 8)
  | 184 => .C_LDSP (2, r 9)
  | 186 => .C_LDSP (3, r 18)
  | 188 => .C_LDSP (4, r 19)
  | 190 => .C_LDSP (5, r 20)
  | 192 => .C_LDSP (6, r 21)
  | 194 => .C_LDSP (7, r 22)
  | 196 => .C_LDSP (8, r 23)
  | 198 => .C_LDSP (9, r 24)
  | 200 => .C_ADDI16SP 7
  | 202 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.StreamAcked.RISCV64
