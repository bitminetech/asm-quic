import Models.QuicLowSRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.LowS.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

abbrev r : BitVec 5 → regidx := .Regidx

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .LOAD (0, r 10, r 11, false, 8))
  | 4 => some (4, .LOAD (8, r 10, r 12, false, 8))
  | 8 => some (4, .LOAD (16, r 10, r 13, false, 8))
  | 12 => some (4, .LOAD (24, r 10, r 14, false, 8))
  | 16 => some (4, .RTYPE (r 12, r 11, r 11, .OR))
  | 20 => some (4, .RTYPE (r 13, r 11, r 11, .OR))
  | 24 => some (4, .RTYPE (r 14, r 11, r 11, .OR))
  | 28 => some (4, .BTYPE (160, r 0, r 11, .BEQ))
  | 32 => some (4, .UTYPE (2, r 11, .AUIPC))
  | 36 => some (4, .ITYPE ((-982), r 11, r 11, .ADDI))
  | 40 => some (4, .ITYPE (0, r 0, r 12, .ADDI))
  | 44 => some (4, .ITYPE (32, r 0, r 5, .ADDI))
  | 48 => some (4, .BTYPE (132, r 5, r 12, .BGEU))
  | 52 => some (4, .RTYPE (r 12, r 10, r 16, .ADD))
  | 56 => some (4, .LOAD (0, r 16, r 13, true, 1))
  | 60 => some (4, .RTYPE (r 12, r 11, r 16, .ADD))
  | 64 => some (4, .LOAD (0, r 16, r 14, true, 1))
  | 68 => some (4, .BTYPE (16, r 13, r 14, .BLTU))
  | 72 => some (4, .BTYPE (108, r 14, r 13, .BLTU))
  | 76 => some (4, .ITYPE (1, r 12, r 12, .ADDI))
  | 80 => some (4, .JAL ((-36), r 0))
  | 84 => some (4, .UTYPE (2, r 11, .AUIPC))
  | 88 => some (4, .ITYPE ((-1002), r 11, r 11, .ADDI))
  | 92 => some (4, .ITYPE (0, r 0, r 12, .ADDI))
  | 96 => some (4, .BTYPE (92, r 5, r 12, .BGEU))
  | 100 => some (4, .RTYPE (r 12, r 10, r 16, .ADD))
  | 104 => some (4, .LOAD (0, r 16, r 13, true, 1))
  | 108 => some (4, .RTYPE (r 12, r 11, r 16, .ADD))
  | 112 => some (4, .LOAD (0, r 16, r 14, true, 1))
  | 116 => some (4, .BTYPE (72, r 13, r 14, .BLTU))
  | 120 => some (4, .BTYPE (12, r 14, r 13, .BLTU))
  | 124 => some (4, .ITYPE (1, r 12, r 12, .ADDI))
  | 128 => some (4, .JAL ((-32), r 0))
  | 132 => some (4, .ITYPE (31, r 0, r 12, .ADDI))
  | 136 => some (4, .ITYPE (0, r 0, r 15, .ADDI))
  | 140 => some (4, .RTYPE (r 12, r 10, r 16, .ADD))
  | 144 => some (4, .LOAD (0, r 16, r 13, true, 1))
  | 148 => some (4, .RTYPE (r 12, r 11, r 17, .ADD))
  | 152 => some (4, .LOAD (0, r 17, r 14, true, 1))
  | 156 => some (4, .RTYPE (r 13, r 14, r 14, .SUB))
  | 160 => some (4, .RTYPE (r 15, r 14, r 14, .SUB))
  | 164 => some (4, .RTYPE (r 0, r 14, r 15, .SLT))
  | 168 => some (4, .STORE (0, r 14, r 16, 1))
  | 172 => some (4, .ITYPE ((-1), r 12, r 12, .ADDI))
  | 176 => some (4, .BTYPE ((-36), r 0, r 12, .BGE))
  | 180 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 184 => some (4, .JALR (0, r 1, r 0))
  | 188 => some (4, .ITYPE (2, r 0, r 10, .ADDI))
  | 192 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  return (4, ← encdec_backwards (halfword (offset + 2) ++ halfword offset))

def ImagePartitionExpected : Prop :=
  ((sites.map fun i => (expandedAt i).get!.1).scanl Nat.add 0) = sites ++ [196]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    (decodeAt offset).run m = .ok (expandedAt offset).get! m

/-- Aligned targets fetch a word. A compressed instruction at offset 2
within a word needs only its own halfword. The linked entry is word-aligned. -/
def FetchExtentExpected : Prop :=
  ∀ offset ∈ sites,
    let width := if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2
    offset % 2 = 0 ∧ offset + width ≤ fetchBytes.length

def FetchDecodeExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat),
    offset ∈ sites →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    fetchDecode.run m = .ok (expandedAt offset) m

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

theorem image_partition : ImagePartitionExpected := by
  unfold ImagePartitionExpected
  decide +kernel

private theorem numericSite {offset : Nat} (inImage : offset ∈ sites) :
    offset = 0 ∨ offset = 4 ∨ offset = 8 ∨ offset = 12 ∨ offset = 16 ∨ offset = 20 ∨ offset = 24 ∨ offset = 28 ∨ offset = 32 ∨ offset = 36 ∨ offset = 40 ∨ offset = 44 ∨ offset = 48 ∨ offset = 52 ∨ offset = 56 ∨ offset = 60 ∨ offset = 64 ∨ offset = 68 ∨ offset = 72 ∨ offset = 76 ∨ offset = 80 ∨ offset = 84 ∨ offset = 88 ∨ offset = 92 ∨ offset = 96 ∨ offset = 100 ∨ offset = 104 ∨ offset = 108 ∨ offset = 112 ∨ offset = 116 ∨ offset = 120 ∨ offset = 124 ∨ offset = 128 ∨ offset = 132 ∨ offset = 136 ∨ offset = 140 ∨ offset = 144 ∨ offset = 148 ∨ offset = 152 ∨ offset = 156 ∨ offset = 160 ∨ offset = 164 ∨ offset = 168 ∨ offset = 172 ∨ offset = 176 ∨ offset = 180 ∨ offset = 184 ∨ offset = 188 ∨ offset = 192 := by
  unfold sites at inImage
  obtain ⟨n, hn, eq⟩ := List.mem_map.mp inImage
  have hn' := List.mem_range.mp hn
  omega

theorem decode_image : DecodeExpected := by
  intro m offset inImage _compressed landingPads _misa
  rcases numericSite inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, landingPads, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem fetch_extent : FetchExtentExpected := by
  intro offset inImage
  rcases numericSite inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem fetch_decode : FetchDecodeExpected := by
  intro mapping m pc offset inside atPC aligned compressed landingPads misa image
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image m offset inside compressed landingPads misa
  have full : isRVC (halfword offset) = false := by
    rcases numericSite inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    rcases numericSite inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, full, ← existsInstruction]
  have lifted :
      ((some <$> decodeAt offset).run m) = .ok (some (expandedAt offset).get!) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeAt
  simp only [run_map, run_bind, run_pure, Bool.false_eq_true, if_false, ↓reduceIte]
  cases (encdec_backwards (halfword (offset + 2) ++ halfword offset)).run m <;> rfl

end Quic.LowS.RISCV64
