import Proofs.QuicRangesAddRISCV64Fetch

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Expanded instructions at the exact linked offsets. -/
def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (16, r 11, r 16, false, 8))
  | 4 => some (2, .ITYPE (4, r 0, r 17, .ADDI))
  | 6 => some (4, .BTYPE (10, r 17, r 16, .BEQ))
  | 10 => some (2, .ITYPE (6, r 0, r 17, .ADDI))
  | 12 => some (4, .BTYPE (226, r 17, r 16, .BNE))
  | 16 => some (4, .LOAD (0, r 10, r 13, true, 1))
  | 20 => some (4, .BTYPE (218, r 13, r 16, .BLTU))
  | 24 => some (2, .LOAD (8, r 11, r 12, false, 8))
  | 26 => some (2, .LOAD (0, r 11, r 11, false, 8))
  | 28 => some (4, .BTYPE (210, r 11, r 12, .BLTU))
  | 32 => some (4, .ITYPE (8, r 10, r 14, .ADDI))
  | 36 => some (4, .SHIFTIOP (4, r 13, r 15, .SLLI))
  | 40 => some (2, .RTYPE (r 14, r 15, r 15, .ADD))
  | 42 => some (4, .BTYPE (68, r 15, r 14, .BEQ))
  | 46 => some (4, .LOAD (8, r 14, r 5, false, 8))
  | 50 => some (4, .BTYPE (8, r 11, r 5, .BGEU))
  | 54 => some (2, .ITYPE (16, r 14, r 14, .ADDI))
  | 56 => some (2, .JAL (-14, r 0))
  | 58 => some (4, .LOAD (0, r 14, r 17, false, 8))
  | 62 => some (4, .BTYPE (48, r 17, r 12, .BLTU))
  | 66 => some (4, .BTYPE (6, r 11, r 17, .BGEU))
  | 70 => some (2, .RTYPE (r 17, r 0, r 11, .ADD))
  | 72 => some (4, .BTYPE (6, r 5, r 12, .BGEU))
  | 76 => some (2, .RTYPE (r 5, r 0, r 12, .ADD))
  | 78 => some (4, .ITYPE (16, r 14, r 16, .ADDI))
  | 82 => some (4, .BTYPE (104, r 15, r 16, .BEQ))
  | 86 => some (4, .LOAD (0, r 16, r 17, false, 8))
  | 90 => some (4, .BTYPE (96, r 17, r 12, .BLTU))
  | 94 => some (4, .LOAD (8, r 16, r 5, false, 8))
  | 98 => some (4, .BTYPE (6, r 5, r 12, .BGEU))
  | 102 => some (2, .RTYPE (r 5, r 0, r 12, .ADD))
  | 104 => some (2, .ITYPE (16, r 16, r 16, .ADDI))
  | 106 => some (2, .ITYPE (-1, r 13, r 13, .ADDI))
  | 108 => some (2, .JAL (-26, r 0))
  | 110 => some (4, .BTYPE (32, r 16, r 13, .BEQ))
  | 114 => some (2, .ITYPE (1, r 13, r 13, .ADDI))
  | 116 => some (2, .RTYPE (r 15, r 0, r 16, .ADD))
  | 118 => some (4, .BTYPE (108, r 14, r 16, .BEQ))
  | 122 => some (2, .ITYPE (-16, r 16, r 16, .ADDI))
  | 124 => some (4, .LOAD (0, r 16, r 17, false, 8))
  | 128 => some (4, .LOAD (8, r 16, r 5, false, 8))
  | 132 => some (4, .STORE (16, r 17, r 16, 8))
  | 136 => some (4, .STORE (24, r 5, r 16, 8))
  | 140 => some (2, .JAL (-22, r 0))
  | 142 => some (2, .ITYPE (4, r 0, r 17, .ADDI))
  | 144 => some (4, .BTYPE (98, r 17, r 16, .BNE))
  | 148 => some (4, .BTYPE (6, r 15, r 14, .BNE))
  | 152 => some (2, .ITYPE (-16, r 14, r 14, .ADDI))
  | 154 => some (4, .LOAD (-16, r 15, r 17, false, 8))
  | 158 => some (4, .BTYPE (6, r 11, r 17, .BGEU))
  | 162 => some (2, .RTYPE (r 17, r 0, r 11, .ADD))
  | 164 => some (4, .LOAD (-8, r 15, r 5, false, 8))
  | 168 => some (4, .BTYPE (6, r 5, r 12, .BGEU))
  | 172 => some (2, .RTYPE (r 5, r 0, r 12, .ADD))
  | 174 => some (4, .ITYPE (-8, r 14, r 13, .ADDI))
  | 178 => some (2, .RTYPE (r 10, r 13, r 13, .SUB))
  | 180 => some (2, .SHIFTIOP (4, r 13, r 13, .SRLI))
  | 182 => some (2, .ITYPE (1, r 13, r 13, .ADDI))
  | 184 => some (2, .RTYPE (r 15, r 0, r 16, .ADD))
  | 186 => some (4, .ITYPE (16, r 14, r 17, .ADDI))
  | 190 => some (4, .BTYPE (36, r 16, r 17, .BEQ))
  | 194 => some (4, .BTYPE (32, r 15, r 17, .BEQ))
  | 198 => some (4, .BTYPE (6, r 15, r 16, .BNE))
  | 202 => some (2, .ITYPE (-16, r 16, r 16, .ADDI))
  | 204 => some (4, .LOAD (0, r 16, r 5, false, 8))
  | 208 => some (4, .STORE (0, r 5, r 17, 8))
  | 212 => some (4, .LOAD (8, r 16, r 5, false, 8))
  | 216 => some (4, .STORE (8, r 5, r 17, 8))
  | 220 => some (2, .ITYPE (16, r 16, r 16, .ADDI))
  | 222 => some (2, .ITYPE (16, r 17, r 17, .ADDI))
  | 224 => some (2, .JAL (-30, r 0))
  | 226 => some (2, .STORE (0, r 11, r 14, 8))
  | 228 => some (2, .STORE (8, r 12, r 14, 8))
  | 230 => some (4, .STORE (0, r 13, r 10, 1))
  | 234 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 236 => some (2, .JALR (0, r 1, r 0))
  | 238 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 240 => some (2, .JALR (0, r 1, r 0))
  | 242 => some (2, .ITYPE (1, r 0, r 10, .ADDI))
  | 244 => some (2, .JALR (0, r 1, r 0))
  | _ => none

private theorem register_decode (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
/-- Pinned Sail decoding and compressed expansion agree with the linked listing. -/
theorem decode_listing (s : RAMMachine) (off : Nat) (inside : off ∈ offsets)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ width raw, (encodedInstruction off).run s = .ok (some (width, raw)) s ∧
      expandedAt off = some (width, expand raw) := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold encodedInstruction
    first | rw [if_pos (by decide : isRVC (halfword _) = true)] |
      rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, register_decode,
      pause_enabled, compressed, noLanding, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩

end Quic.RangesAdd.RISCV64
