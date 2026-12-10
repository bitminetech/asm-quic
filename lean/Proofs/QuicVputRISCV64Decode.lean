import Models.QuicVputRISCV64
import LeanRV64D.Fetch

noncomputable section
namespace Quic.Vput.RISCV64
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

/-- Expanded scalar instructions at each frozen leaf site, independently
transcribed from the linked RISC-V disassembly. -/
def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .LOAD (0, r 10, r 13, false, 8))
  | 2 => some (2, .ITYPE (1, r 0, r 14, .ADDI))
  | 4 => some (4, .ITYPE (64, r 0, r 15, .ADDI))
  | 8 => some (4, .BTYPE (40, r 15, r 13, .BLTU))
  | 12 => some (2, .ITYPE (2, r 0, r 14, .ADDI))
  | 14 => some (2, .UTYPE (4, r 15, .LUI))
  | 16 => some (4, .BTYPE (28, r 15, r 13, .BLTU))
  | 20 => some (2, .ITYPE (4, r 0, r 14, .ADDI))
  | 22 => some (4, .UTYPE (0x40000, r 15, .LUI))
  | 26 => some (4, .BTYPE (12, r 15, r 13, .BLTU))
  | 30 => some (2, .ITYPE (8, r 0, r 14, .ADDI))
  | 32 => some (2, .ITYPE (3, r 0, r 15, .ADDI))
  | 34 => some (2, .SHIFTIOP (62, r 15, r 15, .SLLI))
  | 36 => some (2, .JAL (10, r 0))
  | 38 => some (2, .ITYPE (1, r 0, r 15, .ADDI))
  | 40 => some (2, .SHIFTIOP (31, r 15, r 15, .SLLI))
  | 42 => some (2, .JAL (4, r 0))
  | 44 => some (2, .UTYPE (4, r 15, .LUI))
  | 46 => some (2, .RTYPE (r 15, r 13, r 13, .OR))
  | 48 => some (2, .LOAD (0, r 11, r 15, false, 8))
  | 50 => some (4, .BTYPE (28, r 14, r 15, .BLTU))
  | 54 => some (2, .STORE (0, r 14, r 12, 8))
  | 56 => some (4, .ITYPE (8, r 12, r 15, .ADDI))
  | 60 => some (2, .RTYPE (r 14, r 15, r 15, .ADD))
  | 62 => some (2, .ITYPE (-1, r 15, r 15, .ADDI))
  | 64 => some (4, .STORE (0, r 13, r 15, 1))
  | 68 => some (2, .SHIFTIOP (8, r 13, r 13, .SRLI))
  | 70 => some (2, .ITYPE (-1, r 14, r 14, .ADDI))
  | 72 => some (2, .BTYPE (-10, r 0, r 14, .BNE))
  | 74 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 76 => some (2, .JALR (0, r 1, r 0))
  | 78 => some (2, .ITYPE (1, r 0, r 10, .ADDI))
  | 80 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

private theorem decode0 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 0).run m = .ok (2, .LOAD (0, r 10, r 13, false, 8)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 0) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode2 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 2).run m = .ok (2, .ITYPE (1, r 0, r 14, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 2) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode4 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 4).run m = .ok (4, .ITYPE (64, r 0, r 15, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 4) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode8 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 8).run m = .ok (4, .BTYPE (40, r 15, r 13, .BLTU)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 8) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode12 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 12).run m = .ok (2, .ITYPE (2, r 0, r 14, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 12) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode14 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 14).run m = .ok (2, .UTYPE (4, r 15, .LUI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 14) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode16 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 16).run m = .ok (4, .BTYPE (28, r 15, r 13, .BLTU)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 16) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode20 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 20).run m = .ok (2, .ITYPE (4, r 0, r 14, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 20) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode22 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 22).run m = .ok (4, .UTYPE (0x40000, r 15, .LUI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 22) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode26 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 26).run m = .ok (4, .BTYPE (12, r 15, r 13, .BLTU)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 26) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode30 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 30).run m = .ok (2, .ITYPE (8, r 0, r 14, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 30) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode32 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 32).run m = .ok (2, .ITYPE (3, r 0, r 15, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 32) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode34 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 34).run m = .ok (2, .SHIFTIOP (62, r 15, r 15, .SLLI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 34) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode36 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 36).run m = .ok (2, .JAL (10, r 0)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 36) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode38 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 38).run m = .ok (2, .ITYPE (1, r 0, r 15, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 38) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode40 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 40).run m = .ok (2, .SHIFTIOP (31, r 15, r 15, .SLLI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 40) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode42 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 42).run m = .ok (2, .JAL (4, r 0)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 42) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode44 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 44).run m = .ok (2, .UTYPE (4, r 15, .LUI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 44) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode46 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 46).run m = .ok (2, .RTYPE (r 15, r 13, r 13, .OR)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 46) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode48 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 48).run m = .ok (2, .LOAD (0, r 11, r 15, false, 8)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 48) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode50 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 50).run m = .ok (4, .BTYPE (28, r 14, r 15, .BLTU)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 50) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode54 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 54).run m = .ok (2, .STORE (0, r 14, r 12, 8)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 54) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode56 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 56).run m = .ok (4, .ITYPE (8, r 12, r 15, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 56) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode60 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 60).run m = .ok (2, .RTYPE (r 14, r 15, r 15, .ADD)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 60) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode62 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 62).run m = .ok (2, .ITYPE (-1, r 15, r 15, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 62) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode64 (m : RAMMachine)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt 64).run m = .ok (4, .STORE (0, r 13, r 15, 1)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 64) = false by decide, Bool.false_eq_true, if_false]
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, landingPads, ↓reduceIte]
  rfl

private theorem decode68 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 68).run m = .ok (2, .SHIFTIOP (8, r 13, r 13, .SRLI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 68) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode70 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 70).run m = .ok (2, .ITYPE (-1, r 14, r 14, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 70) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode72 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 72).run m = .ok (2, .BTYPE (-10, r 0, r 14, .BNE)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 72) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode74 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 74).run m = .ok (2, .ITYPE (0, r 0, r 10, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 74) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode76 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 76).run m = .ok (2, .JALR (0, r 1, r 0)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 76) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode78 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 78).run m = .ok (2, .ITYPE (1, r 0, r 10, .ADDI)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 78) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode80 (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (decodeAt 80).run m = .ok (2, .JALR (0, r 1, r 0)) m := by
  unfold decodeAt
  simp only [show isRVC (halfword 80) = true by decide, if_true]
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    pause_enabled, compressed, ↓reduceIte]
  rfl



/-- The Sail decoder and generated compressed expansion agree with the
independent table at every site, without changing machine state. -/
theorem decode_image (offset : Nat) (site : offset ∈ sites) (m : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    ((some <$> decodeAt offset) : SailM (Option (Nat × instruction))).run m =
      .ok (expandedAt offset) m := by
  rw [run_map]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [decode0 m compressed]; rfl
  · rw [decode2 m compressed]; rfl
  · rw [decode4 m landingPads]; rfl
  · rw [decode8 m landingPads]; rfl
  · rw [decode12 m compressed]; rfl
  · rw [decode14 m compressed]; rfl
  · rw [decode16 m landingPads]; rfl
  · rw [decode20 m compressed]; rfl
  · rw [decode22 m landingPads]; rfl
  · rw [decode26 m landingPads]; rfl
  · rw [decode30 m compressed]; rfl
  · rw [decode32 m compressed]; rfl
  · rw [decode34 m compressed]; rfl
  · rw [decode36 m compressed]; rfl
  · rw [decode38 m compressed]; rfl
  · rw [decode40 m compressed]; rfl
  · rw [decode42 m compressed]; rfl
  · rw [decode44 m compressed]; rfl
  · rw [decode46 m compressed]; rfl
  · rw [decode48 m compressed]; rfl
  · rw [decode50 m landingPads]; rfl
  · rw [decode54 m compressed]; rfl
  · rw [decode56 m landingPads]; rfl
  · rw [decode60 m compressed]; rfl
  · rw [decode62 m compressed]; rfl
  · rw [decode64 m landingPads]; rfl
  · rw [decode68 m compressed]; rfl
  · rw [decode70 m compressed]; rfl
  · rw [decode72 m compressed]; rfl
  · rw [decode74 m compressed]; rfl
  · rw [decode76 m compressed]; rfl
  · rw [decode78 m compressed]; rfl
  · rw [decode80 m compressed]; rfl

theorem sites_cover_image :
    (sites.map (fun i => if isRVC (halfword i) then 2 else 4)).scanl Nat.add 0 =
      sites ++ [imageBytes.length] := by
  decide +kernel

#print axioms decode_image
#print axioms sites_cover_image

end Quic.Vput.RISCV64
