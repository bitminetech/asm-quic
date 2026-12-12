import Models.QuicRxLimitsRISCV64

noncomputable section
namespace Quic.RxLimits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 12, r 14, false, 8))
  | 2 => some (4, .SHIFTIOP (62, r 14, r 5, .SRLI))
  | 6 => some (4, .BTYPE (90, r 0, r 5, .BNE))
  | 10 => some (2, .LOAD (8, r 12, r 15, false, 8))
  | 12 => some (4, .LOAD (328, r 10, r 16, false, 8))
  | 16 => some (4, .BTYPE (84, r 14, r 16, .BLTU))
  | 20 => some (4, .LOAD (320, r 10, r 17, false, 8))
  | 24 => some (2, .BTYPE (16, r 0, r 15, .BEQ))
  | 26 => some (2, .ITYPE (-1, r 0, r 5, .ADDI))
  | 28 => some (4, .BTYPE (8, r 5, r 16, .BEQ))
  | 32 => some (4, .BTYPE (68, r 16, r 14, .BNE))
  | 36 => some (4, .BTYPE (64, r 17, r 14, .BLTU))
  | 40 => some (4, .LOAD (336, r 10, r 5, false, 8))
  | 44 => some (4, .BTYPE (52, r 14, r 5, .BLTU))
  | 48 => some (4, .BTYPE (38, r 14, r 17, .BGEU))
  | 52 => some (4, .RTYPE (r 17, r 14, r 5, .SUB))
  | 56 => some (4, .ITYPE (2047, r 11, r 6, .ADDI))
  | 60 => some (4, .LOAD (89, r 6, r 7, false, 8))
  | 64 => some (2, .RTYPE (r 7, r 5, r 5, .ADD))
  | 66 => some (4, .BTYPE (30, r 7, r 5, .BLTU))
  | 70 => some (4, .LOAD (81, r 6, r 7, false, 8))
  | 74 => some (4, .BTYPE (22, r 5, r 7, .BLTU))
  | 78 => some (4, .STORE (320, r 14, r 10, 8))
  | 82 => some (4, .STORE (89, r 5, r 6, 8))
  | 86 => some (2, .ITYPE (0, r 0, r 5, .ADDI))
  | 88 => some (2, .BTYPE (14, r 0, r 15, .BEQ))
  | 90 => some (4, .STORE (328, r 14, r 10, 8))
  | 94 => some (2, .JAL (8, r 0))
  | 96 => some (2, .ITYPE (3, r 0, r 5, .ADDI))
  | 98 => some (2, .JAL (4, r 0))
  | 100 => some (2, .ITYPE (6, r 0, r 5, .ADDI))
  | 102 => some (4, .STORE (0, r 5, r 13, 8))
  | 106 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 108 => some (2, .JALR (0, r 1, r 0))
  | _ => none

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl
private theorem run_decode_register (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

theorem partition :
    ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [bodyLength] := by
  decide +kernel

theorem decode_image (m : RAMMachine) (offset : Nat) (inImage : offset ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt offset).run m = .ok (expandedAt offset).get! m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] |
       rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

theorem fetch_extent (offset : Nat) (inImage : offset ∈ sites) :
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Quic.RxLimits.RISCV64
