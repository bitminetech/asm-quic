import Models.RISCV64Dispatch
import Expected.QuicHeapAllocRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.HeapAlloc.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

private abbrev r : BitVec 5 → regidx := .Regidx

def instructionAt : Nat → instruction
  | 0 => .LOAD (952, r 10, r 13, false, 8)
  | 4 => .LOAD (0, r 11, r 11, false, 8)
  | 8 => .ITYPE (-16, r 13, r 14, .ADDI)
  | 12 => .BTYPE (204, r 11, r 14, .BLTU)
  | 16 => .ITYPE (16, r 11, r 11, .ADDI)
  | 20 => .ITYPE (6, r 0, r 14, .ADDI)
  | 24 => .ITYPE (64, r 0, r 15, .ADDI)
  | 28 => .BTYPE (16, r 11, r 15, .BGEU)
  | 32 => .RTYPE (r 15, r 15, r 15, .ADD)
  | 36 => .ITYPE (1, r 14, r 14, .ADDI)
  | 40 => .JAL (-12, r 0)
  | 44 => .ITYPE (0, r 14, r 16, .ADDI)
  | 48 => .ITYPE (968, r 10, r 17, .ADDI)
  | 52 => .ITYPE (-1, r 0, r 5, .ADDI)
  | 56 => .SHIFTIOP (3, r 14, r 6, .SLLI)
  | 60 => .RTYPE (r 6, r 17, r 6, .ADD)
  | 64 => .LOAD (0, r 6, r 7, false, 8)
  | 68 => .BTYPE (20, r 5, r 7, .BNE)
  | 72 => .BTYPE (144, r 13, r 15, .BEQ)
  | 76 => .RTYPE (r 15, r 15, r 15, .ADD)
  | 80 => .ITYPE (1, r 14, r 14, .ADDI)
  | 84 => .JAL (-28, r 0)
  | 88 => .LOAD (944, r 10, r 13, false, 8)
  | 92 => .RTYPE (r 13, r 10, r 13, .ADD)
  | 96 => .RTYPE (r 7, r 13, r 11, .ADD)
  | 100 => .LOAD (8, r 11, r 6, false, 8)
  | 104 => .SHIFTIOP (3, r 14, r 7, .SLLI)
  | 108 => .RTYPE (r 7, r 17, r 7, .ADD)
  | 112 => .STORE (0, r 6, r 7, 8)
  | 116 => .BTYPE (12, r 5, r 6, .BEQ)
  | 120 => .RTYPE (r 6, r 13, r 6, .ADD)
  | 124 => .STORE (16, r 5, r 6, 8)
  | 128 => .BTYPE (56, r 16, r 14, .BEQ)
  | 132 => .ITYPE (-1, r 14, r 14, .ADDI)
  | 136 => .SHIFTIOP (1, r 15, r 15, .SRLI)
  | 140 => .RTYPE (r 15, r 11, r 6, .ADD)
  | 144 => .STORE (0, r 14, r 6, 4)
  | 148 => .ITYPE (1, r 0, r 7, .ADDI)
  | 152 => .STORE (4, r 7, r 6, 4)
  | 156 => .STORE (8, r 5, r 6, 8)
  | 160 => .STORE (16, r 5, r 6, 8)
  | 164 => .RTYPE (r 13, r 6, r 6, .SUB)
  | 168 => .SHIFTIOP (3, r 14, r 7, .SLLI)
  | 172 => .RTYPE (r 7, r 17, r 7, .ADD)
  | 176 => .STORE (0, r 6, r 7, 8)
  | 180 => .JAL (-52, r 0)
  | 184 => .STORE (0, r 16, r 11, 4)
  | 188 => .STORE (4, r 0, r 11, 4)
  | 192 => .LOAD (960, r 10, r 14, false, 8)
  | 196 => .RTYPE (r 15, r 14, r 14, .ADD)
  | 200 => .STORE (960, r 14, r 10, 8)
  | 204 => .RTYPE (r 10, r 11, r 11, .SUB)
  | 208 => .ITYPE (16, r 11, r 11, .ADDI)
  | 212 => .JAL (8, r 0)
  | 216 => .ITYPE (0, r 0, r 11, .ADDI)
  | 220 => .STORE (0, r 11, r 12, 8)
  | 224 => .ITYPE (0, r 0, r 10, .ADDI)
  | 228 => .JALR (0, r 1, r 0)
  | _ => .JALR (0, r 1, r 0)

private theorem run_decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option linter.unusedSimpArgs false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ sites)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (imageWord off)).run s = .ok (instructionAt off) s := by
  change off ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228] at inImage
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, landing, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem image_extent (off : Nat) (site : off ∈ sites) :
    off % 4 = 0 ∧ off + 4 ≤ imageBytes.length ∧ isRVC (halfword off) = false := by
  change off ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228] at site
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- The pinned Sail dispatcher reduced at each decoded PC, with the Linux
ordinary-memory interpretation applied only to the selected handler. -/
private def selectedHandlers : List (SailM ExecutionResult) :=
  [rvDispatch[instructionAt 0], rvDispatch[instructionAt 4],
   rvDispatch[instructionAt 8], rvDispatch[instructionAt 12],
   rvDispatch[instructionAt 16], rvDispatch[instructionAt 20],
   rvDispatch[instructionAt 24], rvDispatch[instructionAt 28],
   rvDispatch[instructionAt 32], rvDispatch[instructionAt 36],
   rvDispatch[instructionAt 40], rvDispatch[instructionAt 44],
   rvDispatch[instructionAt 48], rvDispatch[instructionAt 52],
   rvDispatch[instructionAt 56], rvDispatch[instructionAt 60],
   rvDispatch[instructionAt 64], rvDispatch[instructionAt 68],
   rvDispatch[instructionAt 72], rvDispatch[instructionAt 76],
   rvDispatch[instructionAt 80], rvDispatch[instructionAt 84],
   rvDispatch[instructionAt 88], rvDispatch[instructionAt 92],
   rvDispatch[instructionAt 96], rvDispatch[instructionAt 100],
   rvDispatch[instructionAt 104], rvDispatch[instructionAt 108],
   rvDispatch[instructionAt 112], rvDispatch[instructionAt 116],
   rvDispatch[instructionAt 120], rvDispatch[instructionAt 124],
   rvDispatch[instructionAt 128], rvDispatch[instructionAt 132],
   rvDispatch[instructionAt 136], rvDispatch[instructionAt 140],
   rvDispatch[instructionAt 144], rvDispatch[instructionAt 148],
   rvDispatch[instructionAt 152], rvDispatch[instructionAt 156],
   rvDispatch[instructionAt 160], rvDispatch[instructionAt 164],
   rvDispatch[instructionAt 168], rvDispatch[instructionAt 172],
   rvDispatch[instructionAt 176], rvDispatch[instructionAt 180],
   rvDispatch[instructionAt 184], rvDispatch[instructionAt 188],
   rvDispatch[instructionAt 192], rvDispatch[instructionAt 196],
   rvDispatch[instructionAt 200], rvDispatch[instructionAt 204],
   rvDispatch[instructionAt 208], rvDispatch[instructionAt 212],
   rvDispatch[instructionAt 216], rvDispatch[instructionAt 220],
   rvDispatch[instructionAt 224], rvDispatch[instructionAt 228]]

set_option maxHeartbeats 3000000 in
theorem execute_agrees (off : Nat) (site : off ∈ sites) :
    executeLeaf (instructionAt off) = selectedHandlers[off / 4]?.getD (pure (.Illegal_Instruction ())) := by
  change off ∈ [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228] at site
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : LoadedEntry load a) (frame : ProtectedFrame a.footprint a.initial s)
    (site : off ∈ sites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off))
    (next : Address)
    (effect : (executeLeaf (instructionAt off)).run
      (put s .nextPC (load.actualEntry + BitVec.ofNat 64 off + 4#64)) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  let address := load.actualEntry + BitVec.ofNat 64 off
  have even : address.toNat % 2 = 0 := by
    have aligned := entry.alignedPC
    have offAligned := (image_extent off site).1
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, compressed, landing⟩ := entry.live s frame
  have grant := entry.fetch s frame off site
  have fetched := fetch_from_mapping address (halfword off) (halfword (off+2))
    pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩
  have base : (fetch ()).run s = .ok (.F_Base (imageWord off)) s := by
    simpa only [(image_extent off site).2.2, Bool.false_eq_true, if_false, imageWord] using fetched
  rw [execute_agrees off site] at effect
  refine retire_base executeLeaf _ _ address next pc base
    (decode_image s off site landing) ?_ atNext
  rw [execute_agrees off site]
  exact effect

theorem site_bound {off : Nat} (h : off ∈ sites) : off < 232 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hi
  omega

theorem site_injective {base : Address} {i j : Nat} (hi : i ∈ sites) (hj : j ∈ sites)
    (pc : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b

theorem first_return_unique {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (x : Steps base xs s u) (y : Steps base ys s t)
    (h : u.regs.get? .PC = t.regs.get? .PC)
    (outside : ∀ i ∈ sites, u.regs.get? .PC ≠ some (base + BitVec.ofNat 64 i)) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | nil s =>
    cases y with
    | nil => exact ⟨rfl, rfl⟩
    | next site pc _ _ => exact False.elim (outside _ site pc)
  | @next s v u i xs site pc step rest ih =>
    cases y with
    | nil => exact False.elim (outside _ site (h.trans pc))
    | @next _ w _ j ys site' pc' step' tail =>
      have same := site_injective site site' (Option.some.inj (pc.symm.trans pc'))
      subst j
      have eq : v = w := by
        have same := step.symm.trans step'
        cases same
        rfl
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail h outside
      exact ⟨rfl, rfl⟩

end Quic.HeapAlloc.RISCV64
