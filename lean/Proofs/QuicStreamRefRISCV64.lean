import Models.QuicStreamRefRISCV64
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.StreamRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

private abbrev cr : BitVec 3 → cregidx := .Cregidx

def site : Nat → instruction
  | 0 => .C_LD (6, cr 5, cr 6)
  | 2 => .SHIFTIOP (4, r 14, r 15, .SLLI)
  | 6 => .C_ADD (r 15, r 13)
  | 8 => .ITYPE (64, r 15, r 15, .ADDI)
  | 12 => .LOAD (0, r 10, r 16, true, 1)
  | 16 => .LOAD (0, r 11, r 17, true, 2)
  | 20 => .LOAD (0, r 12, r 5, true, 4)
  | 24 => .C_SLLI (16, r 17)
  | 26 => .RTYPE (r 17, r 16, r 16, .OR)
  | 30 => .C_SLLI (32, r 5)
  | 32 => .RTYPE (r 5, r 16, r 16, .OR)
  | 36 => .STORE (0, r 16, r 15, 8)
  | 40 => .STORE (8, r 0, r 15, 8)
  | 44 => .C_ADDI (1, r 14)
  | 46 => .C_SD (6, cr 5, cr 6)
  | 48 => .C_LI (0, r 10)
  | 50 => .C_JR (r 1)
  | _ => .C_LI (0, r 0)

private theorem decode_register (bits : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards bits).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb bits 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxHeartbeats 6000000 in
theorem decode_linked (s : RAMMachine) (off : Nat) (inImage : off ∈ offsets)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (if isRVC (half off) then encdec_compressed_backwards (half off)
      else encdec_backwards (word off)).run s = .ok (site off) s := by
  simp only [offsets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change EStateM.run (if isRVC _ then _ else _) s = _
    simp only [site]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing, pause_enabled, ↓reduceIte]
    rfl

def expandedSite : Nat → instruction
  | 0 => .LOAD (48, r 13, r 14, false, 8)
  | 2 => .SHIFTIOP (4, r 14, r 15, .SLLI)
  | 6 => .RTYPE (r 13, r 15, r 15, .ADD)
  | 8 => .ITYPE (64, r 15, r 15, .ADDI)
  | 12 => .LOAD (0, r 10, r 16, true, 1)
  | 16 => .LOAD (0, r 11, r 17, true, 2)
  | 20 => .LOAD (0, r 12, r 5, true, 4)
  | 24 => .SHIFTIOP (16, r 17, r 17, .SLLI)
  | 26 => .RTYPE (r 17, r 16, r 16, .OR)
  | 30 => .SHIFTIOP (32, r 5, r 5, .SLLI)
  | 32 => .RTYPE (r 5, r 16, r 16, .OR)
  | 36 => .STORE (0, r 16, r 15, 8)
  | 40 => .STORE (8, r 0, r 15, 8)
  | 44 => .ITYPE (1, r 14, r 14, .ADDI)
  | 46 => .STORE (48, r 14, r 13, 8)
  | 48 => .ITYPE (0, r 0, r 10, .ADDI)
  | 50 => .JALR (0, r 1, r 0)
  | _ => .C_LI (0, r 0)

theorem expand_linked (off : Nat) (inImage : off ∈ offsets) :
    expand (site off) = expandedSite off := by
  simp only [offsets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamRef.RISCV64
