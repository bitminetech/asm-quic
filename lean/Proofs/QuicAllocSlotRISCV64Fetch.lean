import Models.RISCV64Dispatch
import Expected.QuicAllocSlotRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.AllocSlot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

private abbrev r : BitVec 5 → regidx := .Regidx

def instructionAt : Nat → instruction
  | 0 => .LOAD (0, r 11, r 11, false, 8)
  | 4 => .LOAD (0, r 12, r 12, false, 8)
  | 8 => .ITYPE (0, r 10, r 5, .ADDI)
  | 12 => .BTYPE (80, r 0, r 11, .BEQ)
  | 16 => .LOAD (4, r 5, r 6, true, 4)
  | 20 => .BTYPE (16, r 0, r 6, .BEQ)
  | 24 => .RTYPE (r 12, r 5, r 5, .ADD)
  | 28 => .ITYPE (-1, r 11, r 11, .ADDI)
  | 32 => .JAL (-20, r 0)
  | 36 => .LOAD (0, r 5, r 6, true, 4)
  | 40 => .ADDIW (1, r 6, r 6)
  | 44 => .STORE (0, r 6, r 5, 4)
  | 48 => .ITYPE (1, r 0, r 6, .ADDI)
  | 52 => .STORE (4, r 6, r 5, 4)
  | 56 => .ITYPE (-8, r 12, r 12, .ADDI)
  | 60 => .RTYPE (r 12, r 5, r 6, .ADD)
  | 64 => .STORE (0, r 0, r 6, 8)
  | 68 => .ITYPE (-8, r 12, r 6, .ADDI)
  | 72 => .BTYPE (-16, r 0, r 6, .BNE)
  | 76 => .RTYPE (r 10, r 5, r 5, .SUB)
  | 80 => .STORE (0, r 5, r 13, 8)
  | 84 => .ITYPE (0, r 0, r 10, .ADDI)
  | 88 => .JALR (0, r 1, r 0)
  | 92 => .ITYPE (1, r 0, r 10, .ADDI)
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
  change off ∈ [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96] at inImage
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, landing, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem image_extent (off : Nat) (site : off ∈ sites) :
    off % 4 = 0 ∧ off + 4 ≤ imageBytes.length ∧ isRVC (halfword off) = false := by
  change off ∈ [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96] at site
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
   rvDispatch[instructionAt 96]]

theorem execute_agrees (off : Nat) (site : off ∈ sites) :
    executeLeaf (instructionAt off) = selectedHandlers[off / 4]?.getD (pure (.Illegal_Instruction ())) := by
  change off ∈ [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96] at site
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

end Quic.AllocSlot.RISCV64
