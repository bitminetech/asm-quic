import Expected.QuicRefAckedRISCV64Image
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.RefAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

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
  | 28 => .LOAD (0, r 8, r 5, true, 1)
  | 32 => .C_LI (2, r 6)
  | 34 => .BTYPE (10, r 6, r 5, .BEQ)
  | 38 => .C_LI (7, r 6)
  | 40 => .BTYPE (66, r 6, r 5, .BNE)
  | 44 => .C_ADDI4SPN (cr 4, 20)
  | 46 => .JAL (418, r 1)
  | 50 => .C_LDSP (10, r 10)
  | 52 => .C_BEQZ (27, cr 2)
  | 54 => .LOAD (0, r 8, r 5, true, 1)
  | 58 => .C_LI (7, r 6)
  | 60 => .BTYPE (36, r 6, r 5, .BEQ)
  | 64 => .C_LD (1, cr 0, cr 3)
  | 66 => .C_SLLI (16, r 11)
  | 68 => .C_SRLI (16, cr 3)
  | 70 => .LOAD (14, r 8, r 12, true, 2)
  | 74 => .LOAD (1, r 8, r 13, true, 1)
  | 78 => .C_ANDI (1, cr 5)
  | 80 => .C_SDSP (11, r 11)
  | 82 => .C_SDSP (12, r 12)
  | 84 => .C_SDSP (13, r 13)
  | 86 => .C_MV (r 10, r 9)
  | 88 => .C_ADDI4SPN (cr 3, 20)
  | 90 => .JAL (4758, r 1)
  | 94 => .C_J 6
  | 96 => .C_ADD (r 10, r 9)
  | 98 => .ITYPE (48, r 10, r 10, .ADDI)
  | 102 => .JAL (5322, r 1)
  | 106 => .C_LI (0, r 10)
  | 108 => .C_LDSP (0, r 1)
  | 110 => .C_LDSP (1, r 8)
  | 112 => .C_LDSP (2, r 9)
  | 114 => .C_LDSP (3, r 18)
  | 116 => .C_LDSP (4, r 19)
  | 118 => .C_LDSP (5, r 20)
  | 120 => .C_LDSP (6, r 21)
  | 122 => .C_LDSP (7, r 22)
  | 124 => .C_LDSP (8, r 23)
  | 126 => .C_LDSP (9, r 24)
  | 128 => .C_ADDI16SP 7
  | 130 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.RefAcked.RISCV64
