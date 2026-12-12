import Expected.QuicDerSigPutRISCV64Baseline
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.DerIntPut.RISCV64 (r)

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (2, .ITYPE (-48, r 2, r 2, .ADDI))
  | 2 => some (2, .STORE (40, r 1, r 2, 8))
  | 4 => some (2, .STORE (0, r 10, r 2, 8))
  | 6 => some (2, .STORE (8, r 11, r 2, 8))
  | 8 => some (2, .STORE (16, r 12, r 2, 8))
  | 10 => some (2, .ITYPE (2, r 11, r 11, .ADDI))
  | 12 => some (2, .ITYPE (24, r 2, r 12, .ADDI))
  | 14 => some (4, .JAL (-110, r 1))
  | 18 => some (2, .LOAD (0, r 2, r 10, false, 8))
  | 20 => some (4, .ITYPE (32, r 10, r 10, .ADDI))
  | 24 => some (2, .LOAD (8, r 2, r 11, false, 8))
  | 26 => some (2, .LOAD (24, r 2, r 13, false, 8))
  | 28 => some (2, .ITYPE (2, r 11, r 11, .ADDI))
  | 30 => some (2, .RTYPE (r 13, r 11, r 11, .ADD))
  | 32 => some (2, .ITYPE (32, r 2, r 12, .ADDI))
  | 34 => some (4, .JAL (-130, r 1))
  | 38 => some (2, .LOAD (24, r 2, r 10, false, 8))
  | 40 => some (2, .LOAD (32, r 2, r 13, false, 8))
  | 42 => some (2, .RTYPE (r 13, r 10, r 10, .ADD))
  | 44 => some (2, .LOAD (8, r 2, r 11, false, 8))
  | 46 => some (4, .ITYPE (48, r 0, r 13, .ADDI))
  | 50 => some (4, .STORE (0, r 13, r 11, 1))
  | 54 => some (4, .STORE (1, r 10, r 11, 1))
  | 58 => some (2, .ITYPE (2, r 10, r 10, .ADDI))
  | 60 => some (2, .LOAD (16, r 2, r 12, false, 8))
  | 62 => some (2, .STORE (0, r 10, r 12, 8))
  | 64 => some (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 66 => some (2, .LOAD (40, r 2, r 1, false, 8))
  | 68 => some (2, .ITYPE (48, r 2, r 2, .ADDI))
  | 70 => some (2, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, expand (← encdec_backwards (halfword (offset + 2) ++ low)))

theorem imagePartition :
    ((offsetsRISCV64.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) =
      offsetsRISCV64 ++ [imageRISCV64.length] := by decide +kernel

theorem fetchExtent : ∀ offset ∈ offsetsRISCV64,
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ fetchBytes.length := by decide +kernel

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

theorem decodeImage (m : RAMMachine) (offset : Nat) (inside : offset ∈ offsetsRISCV64)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (misa : m.regs.get? .misa = some 0x800000000014112d#64) :
    (decodeAt offset).run m = .ok (expandedAt offset).get! m := by
  simp only [offsetsRISCV64, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem fetchImage (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat)
    (inside : offset ∈ offsetsRISCV64) (atPC : m.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (misa : m.regs.get? .misa = some 0x800000000014112d#64)
    (image : InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2))) :
    fetchDecode.run m = .ok (expandedAt offset) m := by
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decodeImage m offset inside compressed landingPads misa
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    simp only [offsetsRISCV64, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, ← existsInstruction]
  have lifted :
      ((some <$> decodeAt offset).run m) = .ok (some (expandedAt offset).get!) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeAt
  by_cases hc : isRVC (halfword offset) = true
  · simp only [hc, if_pos, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword offset)).run m <;> rfl
  · simp only [hc, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (offset + 2) ++ halfword offset)).run m <;> rfl

end Quic.DerSigPut.RISCV64
