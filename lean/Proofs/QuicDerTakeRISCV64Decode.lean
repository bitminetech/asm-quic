import Models.QuicDerTakeRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.DerTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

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
    offset = 0 ∨ offset = 4 ∨ offset = 8 ∨ offset = 12 ∨ offset = 16 ∨ offset = 20 ∨ offset = 24 ∨ offset = 28 ∨ offset = 32 ∨ offset = 36 ∨ offset = 40 ∨ offset = 44 ∨ offset = 48 ∨ offset = 52 ∨ offset = 56 ∨ offset = 60 ∨ offset = 64 ∨ offset = 68 ∨ offset = 72 ∨ offset = 76 ∨ offset = 80 ∨ offset = 84 ∨ offset = 88 ∨ offset = 92 ∨ offset = 96 ∨ offset = 100 ∨ offset = 104 ∨ offset = 108 ∨ offset = 112 ∨ offset = 116 ∨ offset = 120 ∨ offset = 124 ∨ offset = 128 ∨ offset = 132 ∨ offset = 136 ∨ offset = 140 ∨ offset = 144 ∨ offset = 148 ∨ offset = 152 ∨ offset = 156 ∨ offset = 160 ∨ offset = 164 ∨ offset = 168 ∨ offset = 172 := by
  unfold sites at inImage
  obtain ⟨n, hn, eq⟩ := List.mem_map.mp inImage
  have hn' := List.mem_range.mp hn
  omega

theorem decode_image : DecodeExpected := by
  intro m offset inImage _compressed landingPads _misa
  rcases numericSite inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, landingPads, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem fetch_extent : FetchExtentExpected := by
  intro offset inImage
  rcases numericSite inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem fetch_decode : FetchDecodeExpected := by
  intro mapping m pc offset inside atPC aligned compressed landingPads misa image
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image m offset inside compressed landingPads misa
  have full : isRVC (halfword offset) = false := by
    rcases numericSite inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    rcases numericSite inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, full, ← existsInstruction]
  have lifted :
      ((some <$> decodeAt offset).run m) = .ok (some (expandedAt offset).get!) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeAt
  simp only [run_map, run_bind, run_pure, Bool.false_eq_true, if_false, ↓reduceIte]
  cases (encdec_backwards (halfword (offset + 2) ++ halfword offset)).run m <;> rfl

end Quic.DerTake.RISCV64
