import Expected.QuicConfirmRISCV64Local
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.Confirm.Machine.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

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
  | 22 => .C_MV (r 18, r 10)
  | 24 => .C_LD (0, cr 3, cr 1)
  | 26 => .C_SDSP (14, r 9)
  | 28 => .C_ADD (r 9, r 18)
  | 30 => .LOAD (72, r 9, r 5, false, 8)
  | 34 => .ITYPE (8, r 5, r 5, .ORI)
  | 38 => .STORE (72, r 5, r 9, 8)
  | 42 => .C_LI (1, r 6)
  | 44 => .C_SDSP (15, r 6)
  | 46 => .C_ADDI4SPN (cr 3, 28)
  | 48 => .JAL (-240, r 1)
  | 52 => .LOAD (2032, r 9, r 10, false, 8)
  | 56 => .C_SDSP (14, r 10)
  | 58 => .C_ADDI4SPN (cr 3, 28)
  | 60 => .C_MV (r 10, r 18)
  | 62 => .JAL (-33806, r 1)
  | 66 => .STORE (2032, r 0, r 9, 8)
  | 70 => .C_LI (0, r 10)
  | 72 => .C_LDSP (0, r 1)
  | 74 => .C_LDSP (1, r 8)
  | 76 => .C_LDSP (2, r 9)
  | 78 => .C_LDSP (3, r 18)
  | 80 => .C_LDSP (4, r 19)
  | 82 => .C_LDSP (5, r 20)
  | 84 => .C_LDSP (6, r 21)
  | 86 => .C_LDSP (7, r 22)
  | 88 => .C_LDSP (8, r 23)
  | 90 => .C_LDSP (9, r 24)
  | 92 => .C_ADDI16SP (8)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.Confirm.Machine.RISCV64
