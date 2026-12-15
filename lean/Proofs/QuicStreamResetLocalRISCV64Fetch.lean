import Expected.QuicStreamResetLocalRISCV64Machine
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamResetLocal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def imageWord (off : Nat) : BitVec 32 := halfword (off+2) ++ halfword off
def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4

theorem site_bound {off : Nat} (h : off ∈ rvSites) : off < 72 := by
  have checked : ∀ k ∈ rvSites, k < 72 := by decide +kernel
  exact checked off h

theorem site_even {off : Nat} (h : off ∈ rvSites) : off % 2 = 0 := by
  have checked : ∀ k ∈ rvSites, k % 2 = 0 := by decide +kernel
  exact checked off h

theorem site_injective {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (pc : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b


abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

def instructionAt : Nat → instruction
  | 0 => .C_ADDI (-16, r 2)
  | 2 => .C_SDSP (1, r 1)
  | 4 => .C_LD (0, cr 3, cr 5)
  | 6 => .C_ADD (r 13, r 10)
  | 8 => .C_LD (0, cr 4, cr 6)
  | 10 => .C_SD (8, cr 5, cr 6)
  | 12 => .LOAD (48, r 13, r 5, false, 8)
  | 16 => .C_MV (r 6, r 5)
  | 18 => .C_LI (1, r 31)
  | 20 => .C_SLLI (11, r 31)
  | 22 => .RTYPE (r 31, r 6, r 6, .AND)
  | 26 => .BTYPE (38, r 0, r 6, .BNE)
  | 30 => .C_LUI (5, r 31)
  | 32 => .ITYPE (-1536, r 31, r 31, .ADDI)
  | 36 => .RTYPE (r 31, r 5, r 5, .OR)
  | 40 => .ITYPE (256, r 5, r 6, .ANDI)
  | 44 => .BTYPE (8, r 0, r 6, .BNE)
  | 48 => .ITYPE (1280, r 5, r 5, .ORI)
  | 52 => .ITYPE (-13, r 5, r 5, .ANDI)
  | 56 => .STORE (48, r 5, r 13, 8)
  | 60 => .JAL (68, r 1)
  | 64 => .C_LI (0, r 10)
  | 66 => .C_LDSP (1, r 1)
  | 68 => .C_ADDI (16, r 2)
  | 70 => .C_JR (r 1)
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
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.StreamResetLocal.RISCV64
