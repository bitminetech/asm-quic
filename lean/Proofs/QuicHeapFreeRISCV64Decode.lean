import Proofs.QuicHeapFreeRISCV64Fetch

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

def instructionAt : Nat → instruction
  | 0 => .C_LD (0, cr 3, cr 3)
  | 2 => .C_BEQZ (94, cr 3)
  | 4 => .C_MV (r 12, r 10)
  | 6 => .LOAD (944, r 12, r 17, false, 8)
  | 10 => .RTYPE (r 17, r 11, r 10, .SUB)
  | 14 => .C_ADDI (-16, r 10)
  | 16 => .C_ADD (r 17, r 12)
  | 18 => .LOAD (952, r 12, r 15, false, 8)
  | 22 => .C_LI (0, r 6)
  | 24 => .ITYPE (1, r 15, r 16, .ANDI)
  | 28 => .BTYPE (10, r 0, r 16, .BNE)
  | 32 => .C_SRLI (1, cr 7)
  | 34 => .C_ADDI (1, r 6)
  | 36 => .C_J (-6)
  | 38 => .ITYPE (968, r 12, r 7, .ADDI)
  | 42 => .RTYPE (r 10, r 17, r 14, .ADD)
  | 46 => .LOAD (0, r 14, r 5, true, 4)
  | 50 => .C_LI (1, r 15)
  | 52 => .RTYPE (r 5, r 15, r 15, .SLL)
  | 56 => .LOAD (960, r 12, r 16, false, 8)
  | 60 => .RTYPE (r 15, r 16, r 16, .SUB)
  | 64 => .STORE (960, r 16, r 12, 8)
  | 68 => .BTYPE (84, r 6, r 5, .BGEU)
  | 72 => .C_LI (1, r 15)
  | 74 => .RTYPE (r 5, r 15, r 15, .SLL)
  | 78 => .C_XOR (cr 7, cr 2)
  | 80 => .RTYPE (r 15, r 17, r 16, .ADD)
  | 84 => .LOAD (4, r 16, r 14, true, 4)
  | 88 => .C_BEQZ (32, cr 6)
  | 90 => .LOAD (0, r 16, r 14, true, 4)
  | 94 => .BTYPE (58, r 5, r 14, .BNE)
  | 98 => .LOAD (8, r 16, r 11, false, 8)
  | 102 => .LOAD (16, r 16, r 12, false, 8)
  | 106 => .C_LI (-1, r 14)
  | 108 => .BTYPE (12, r 14, r 12, .BEQ)
  | 112 => .RTYPE (r 12, r 17, r 13, .ADD)
  | 116 => .C_SD (1, cr 5, cr 3)
  | 118 => .C_J (5)
  | 120 => .SHIFTIOP (3, r 5, r 13, .SLLI)
  | 124 => .C_ADD (r 13, r 7)
  | 126 => .C_SD (0, cr 5, cr 3)
  | 128 => .BTYPE (10, r 14, r 11, .BEQ)
  | 132 => .RTYPE (r 11, r 17, r 13, .ADD)
  | 136 => .C_SD (2, cr 5, cr 4)
  | 138 => .STORE (4, r 0, r 16, 4)
  | 142 => .BTYPE (6, r 10, r 15, .BGEU)
  | 146 => .C_MV (r 10, r 15)
  | 148 => .C_ADDI (1, r 5)
  | 150 => .C_J (-41)
  | 152 => .RTYPE (r 10, r 17, r 14, .ADD)
  | 156 => .STORE (0, r 5, r 14, 4)
  | 160 => .C_LI (1, r 15)
  | 162 => .C_SW (1, cr 6, cr 7)
  | 164 => .SHIFTIOP (3, r 5, r 13, .SLLI)
  | 168 => .C_ADD (r 13, r 7)
  | 170 => .C_LD (0, cr 5, cr 7)
  | 172 => .C_SD (1, cr 6, cr 7)
  | 174 => .C_LI (-1, r 11)
  | 176 => .C_SD (2, cr 6, cr 3)
  | 178 => .BTYPE (10, r 11, r 15, .BEQ)
  | 182 => .RTYPE (r 15, r 17, r 11, .ADD)
  | 186 => .C_SD (2, cr 3, cr 2)
  | 188 => .C_SD (0, cr 5, cr 2)
  | 190 => .C_LI (0, r 10)
  | 192 => .C_JR (r 1)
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
theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
      else encdec_backwards (imageWord off)).run s = .ok (instructionAt off) s := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl

end Quic.HeapFree.RISCV64
