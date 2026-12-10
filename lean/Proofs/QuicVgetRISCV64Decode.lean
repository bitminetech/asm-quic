import Requirements.QuicVgetRISCV64
import LeanRV64D.Fetch

noncomputable section
namespace Quic.Vget.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RAMMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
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
set_option linter.unusedSimpArgs false

/-- Scalar instruction table transcribed from the linked RISC-V leaf. -/
def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 11, r 15, false, 8))
  | 2 => some (2, .BTYPE (54, r 0, r 15, .BEQ))
  | 4 => some (4, .LOAD (0, r 10, r 13, true, 1))
  | 8 => some (4, .SHIFTIOP (6, r 13, r 14, .SRLI))
  | 12 => some (2, .ITYPE (1, r 0, r 16, .ADDI))
  | 14 => some (4, .RTYPE (r 14, r 16, r 14, .SLL))
  | 18 => some (4, .BTYPE (38, r 14, r 15, .BLTU))
  | 22 => some (2, .STORE (0, r 14, r 12, 8))
  | 24 => some (4, .ITYPE (63, r 13, r 15, .ANDI))
  | 28 => some (4, .BTYPE (22, r 14, r 16, .BGEU))
  | 32 => some (4, .RTYPE (r 16, r 10, r 17, .ADD))
  | 36 => some (4, .LOAD (0, r 17, r 17, true, 1))
  | 40 => some (2, .SHIFTIOP (8, r 15, r 15, .SLLI))
  | 42 => some (4, .RTYPE (r 17, r 15, r 15, .OR))
  | 46 => some (2, .ITYPE (1, r 16, r 16, .ADDI))
  | 48 => some (2, .JAL (-20, r 0))
  | 50 => some (2, .STORE (8, r 15, r 12, 8))
  | 52 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 54 => some (2, .JALR (0, r 1, r 0))
  | 56 => some (2, .ITYPE (2, r 0, r 10, .ADDI))
  | 58 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

theorem image_partition :
    ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) =
      sites ++ [imageBytes.length] := by decide +kernel

theorem decode_image (m : RAMMachine) (offset : Nat) (inImage : offset ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt offset).run m = .ok (expandedAt offset).get! m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

#print axioms decode_image
#print axioms image_partition
end Quic.Vget.RISCV64
