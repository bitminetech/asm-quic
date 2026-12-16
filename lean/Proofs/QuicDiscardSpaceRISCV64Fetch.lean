import Expected.QuicDiscardSpaceRISCV64Local
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def imageWord (off : Nat) : BitVec 32 := halfword (off+2) ++ halfword off
def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4
abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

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
  | 28 => .C_MV (r 25, r 10)
  | 30 => .C_LD (0, cr 3, cr 1)
  | 32 => .C_ADD (r 9, r 25)
  | 34 => .C_MV (r 18, r 11)
  | 36 => .ITYPE (8, r 18, r 10, .ADDI)
  | 40 => .C_ADDI4SPN (cr 3, 28)
  | 42 => .JAL (-890, r 1)
  | 46 => .C_LDSP (14, r 19)
  | 48 => .C_ADD (r 19, r 9)
  | 50 => .LOAD (0, r 19, r 5, false, 8)
  | 54 => .ITYPE (4, r 5, r 5, .ANDI)
  | 58 => .BTYPE (98, r 0, r 5, .BNE)
  | 62 => .C_LI (4, r 5)
  | 64 => .STORE (0, r 5, r 19, 8)
  | 68 => .C_MV (r 10, r 25)
  | 70 => .C_MV (r 11, r 18)
  | 72 => .JAL (1624, r 1)
  | 76 => .LOAD (368, r 19, r 10, false, 8)
  | 80 => .C_SDSP (14, r 10)
  | 82 => .C_ADDI4SPN (cr 3, 28)
  | 84 => .C_MV (r 10, r 25)
  | 86 => .JAL (-33638, r 1)
  | 90 => .LOAD (392, r 19, r 10, false, 8)
  | 94 => .C_SDSP (14, r 10)
  | 96 => .C_ADDI4SPN (cr 3, 28)
  | 98 => .C_MV (r 10, r 25)
  | 100 => .JAL (-33652, r 1)
  | 104 => .STORE (368, r 0, r 19, 8)
  | 108 => .STORE (392, r 0, r 19, 8)
  | 112 => .STORE (376, r 0, r 19, 8)
  | 116 => .STORE (384, r 0, r 19, 8)
  | 120 => .STORE (40, r 0, r 19, 8)
  | 124 => .C_LI (-1, r 5)
  | 126 => .STORE (48, r 5, r 19, 8)
  | 130 => .STORE (56, r 5, r 19, 8)
  | 134 => .STORE (64, r 5, r 19, 8)
  | 138 => .ITYPE (2047, r 9, r 31, .ADDI)
  | 142 => .STORE (249, r 0, r 31, 8)
  | 146 => .C_MV (r 10, r 9)
  | 148 => .ITYPE (208, r 25, r 11, .ADDI)
  | 152 => .JAL (4008, r 1)
  | 156 => .C_LDSP (0, r 1)
  | 158 => .C_LDSP (1, r 8)
  | 160 => .C_LDSP (2, r 9)
  | 162 => .C_LDSP (3, r 18)
  | 164 => .C_LDSP (4, r 19)
  | 166 => .C_LDSP (5, r 20)
  | 168 => .C_LDSP (6, r 21)
  | 170 => .C_LDSP (7, r 22)
  | 172 => .C_LDSP (8, r 23)
  | 174 => .C_LDSP (9, r 24)
  | 176 => .C_LDSP (10, r 25)
  | 178 => .C_LDSP (11, r 26)
  | 180 => .C_LDSP (12, r 27)
  | 182 => .C_ADDI16SP (8)
  | _ => .C_JR (r 1)

private theorem decode_register (bits : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards bits).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb bits 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 28000000 in
set_option linter.unusedSimpArgs false in
theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
      else encdec_backwards (imageWord off)).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.DiscardSpace.Machine.RISCV64
