import Expected.QuicCrxCompactRISCV64
import Proofs.RISCV64StableRAM
import Proofs.QuicCrxCompactReference

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

abbrev r (x : BitVec 5) : regidx := .Regidx x

def decodedAt : Nat → instruction
  | 0 => .LOAD (416, r 10, r 12, false, 8)
  | 4 => .ITYPE (4, r 0, r 5, .ADDI)
  | 8 => .BTYPE (292, r 12, r 5, .BLTU)
  | 12 => .LOAD (400, r 10, r 13, false, 8)
  | 16 => .LOAD (408, r 10, r 14, false, 8)
  | 20 => .ITYPE (0, r 0, r 15, .ADDI)
  | 24 => .BTYPE (68, r 0, r 12, .BEQ)
  | 28 => .ITYPE (424, r 10, r 16, .ADDI)
  | 32 => .LOAD (0, r 16, r 5, false, 8)
  | 36 => .LOAD (8, r 16, r 15, false, 8)
  | 40 => .BTYPE (260, r 15, r 5, .BGEU)
  | 44 => .BTYPE (12, r 0, r 14, .BEQ)
  | 48 => .BTYPE (252, r 0, r 5, .BNE)
  | 52 => .BTYPE (248, r 14, r 15, .BLTU)
  | 56 => .ITYPE (0, r 12, r 17, .ADDI)
  | 60 => .ITYPE ((-1), r 17, r 17, .ADDI)
  | 64 => .BTYPE (28, r 0, r 17, .BEQ)
  | 68 => .ITYPE (16, r 16, r 16, .ADDI)
  | 72 => .LOAD (0, r 16, r 5, false, 8)
  | 76 => .BTYPE (224, r 5, r 15, .BGEU)
  | 80 => .LOAD (8, r 16, r 15, false, 8)
  | 84 => .BTYPE ((-24), r 15, r 5, .BLTU)
  | 88 => .JAL (212, r 0)
  | 92 => .BTYPE (208, r 14, r 15, .BLTU)
  | 96 => .RTYPE (r 15, r 13, r 5, .ADD)
  | 100 => .BTYPE (200, r 13, r 5, .BLTU)
  | 104 => .SHIFTIOP (62, r 5, r 5, .SRLI)
  | 108 => .BTYPE (192, r 0, r 5, .BNE)
  | 112 => .UTYPE (1, r 5, .LUI)
  | 116 => .ITYPE ((-16), r 5, r 5, .ADDI)
  | 120 => .BTYPE (172, r 15, r 5, .BLTU)
  | 124 => .BTYPE (184, r 0, r 14, .BEQ)
  | 128 => .RTYPE (r 14, r 13, r 13, .ADD)
  | 132 => .STORE (400, r 13, r 10, 8)
  | 136 => .STORE (408, r 0, r 10, 8)
  | 140 => .RTYPE (r 14, r 15, r 15, .SUB)
  | 144 => .RTYPE (r 14, r 11, r 16, .ADD)
  | 148 => .BTYPE (28, r 0, r 15, .BEQ)
  | 152 => .LOAD (0, r 16, r 5, true, 1)
  | 156 => .STORE (0, r 5, r 11, 1)
  | 160 => .ITYPE (1, r 16, r 16, .ADDI)
  | 164 => .ITYPE (1, r 11, r 11, .ADDI)
  | 168 => .ITYPE ((-1), r 15, r 15, .ADDI)
  | 172 => .JAL ((-24), r 0)
  | 176 => .ITYPE (424, r 10, r 16, .ADDI)
  | 180 => .ITYPE (0, r 12, r 17, .ADDI)
  | 184 => .LOAD (8, r 16, r 6, false, 8)
  | 188 => .RTYPE (r 14, r 6, r 6, .SUB)
  | 192 => .STORE (0, r 0, r 16, 8)
  | 196 => .STORE (8, r 6, r 16, 8)
  | 200 => .ITYPE ((-1), r 17, r 17, .ADDI)
  | 204 => .BTYPE (36, r 0, r 17, .BEQ)
  | 208 => .ITYPE (16, r 16, r 16, .ADDI)
  | 212 => .LOAD (0, r 16, r 5, false, 8)
  | 216 => .LOAD (8, r 16, r 6, false, 8)
  | 220 => .RTYPE (r 14, r 5, r 5, .SUB)
  | 224 => .RTYPE (r 14, r 6, r 6, .SUB)
  | 228 => .STORE (0, r 5, r 16, 8)
  | 232 => .STORE (8, r 6, r 16, 8)
  | 236 => .JAL ((-36), r 0)
  | 240 => .LOAD (432, r 10, r 6, false, 8)
  | 244 => .BTYPE (64, r 0, r 6, .BNE)
  | 248 => .ITYPE ((-1), r 12, r 12, .ADDI)
  | 252 => .STORE (416, r 12, r 10, 8)
  | 256 => .ITYPE (424, r 10, r 16, .ADDI)
  | 260 => .BTYPE (48, r 0, r 12, .BEQ)
  | 264 => .LOAD (16, r 16, r 5, false, 8)
  | 268 => .LOAD (24, r 16, r 6, false, 8)
  | 272 => .STORE (0, r 5, r 16, 8)
  | 276 => .STORE (8, r 6, r 16, 8)
  | 280 => .ITYPE (16, r 16, r 16, .ADDI)
  | 284 => .ITYPE ((-1), r 12, r 12, .ADDI)
  | 288 => .JAL ((-28), r 0)
  | 292 => .ITYPE (1, r 0, r 10, .ADDI)
  | 296 => .JALR (0, r 1, r 0)
  | 300 => .ITYPE (2, r 0, r 10, .ADDI)
  | 304 => .JALR (0, r 1, r 0)
  | 308 => .ITYPE (0, r 0, r 10, .ADDI)
  | 312 => .JALR (0, r 1, r 0)
  | _ => .ITYPE (0, r 0, r 0, .ADDI)

private theorem runDecodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem offsetBound (i : Nat) (h : i ∈ offsets) : i + 4 ≤ 316 ∧ i % 4 = 0 := by
  simp only [offsets, List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  have bound : j < 79 := hj
  omega

private theorem notCompressed (i : Nat) (hi : i ∈ offsets) : ¬ isRVC (halfword i) = true := by
  simp only [offsets, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have small : j < 79 := hj
  have cases : j ∈ List.range 79 := List.mem_range.mpr small
  change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] at cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem decodeImage (m : RAMMachine) (i : Nat) (hi : i ∈ offsets)
    (landing : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (halfword (i+2) ++ halfword i)).run m = .ok (decodedAt i) m := by
  simp only [offsets, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have small : j < 79 := hj
  have cases : j ∈ List.range 79 := List.mem_range.mpr small
  change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] at cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, runDecodeReg,
       pauseEnabled, landing, ↓reduceIte]
     rfl)

theorem siteAligned (entry : Loaded l s) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (offset l.actualEntry i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have entryEven : l.actualEntry.toNat % 2 = 0 := by have := entry.entryAligned; omega
  simp [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2^64 by decide), Nat.add_mod, entryEven, even]

theorem decodeFetched (entry : Loaded l s) (frame : ProtectedFrame s.footprint s.machine m)
    (i : Nat) (hi : i ∈ offsets) (pc : m.regs.get? .PC = some (offset l.actualEntry i)) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have even : i % 2 = 0 := by have := (offsetBound i hi).2; omega
  have fetched := fetch_from_mapping (offset l.actualEntry i) (halfword i) (halfword (i+2))
    pc (siteAligned entry i even) (zca_of_frame frame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetchGrant m frame i hi))
  have landing := landing_disabled_of_frame frame entry.misa entry.senvcfg entry.menvcfg entry.user
  simp only [fetchDecode, run_bind, fetched, notCompressed i hi, Bool.false_eq_true,
    if_false, decodeImage m i hi landing, run_pure]

theorem deterministic (stop : Word) : Determinate (step stop) := by
  intro s a b t u left right
  obtain ⟨_, evA, stateA⟩ := left
  obtain ⟨_, evB, stateB⟩ := right
  have same := evA.symm.trans evB
  cases s
  cases t
  cases u
  simp_all

theorem stopped (h : s.machine.regs.get? .PC = some stop) (o : Observation) (t : Guest) :
    ¬ step stop s o t := fun step => step.1 h

end Quic.CrxCompact.RISCV64
