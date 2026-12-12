import Expected.QuicSigalgsOkRISCV64Baseline
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.SigalgsOk.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def decodedAt (i : Nat) : Nat × instruction := (expandedAt i).get!

private theorem run_decode_register (w : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem image_partition : ImagePartitionExpected := by
  unfold ImagePartitionExpected
  decide +kernel

theorem allSites {i} (site : i ∈ sites) :
    i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 10 ∨ i = 12 ∨ i = 14 ∨ i = 18 ∨ i = 22 ∨ i = 24 ∨ i = 28 ∨ i = 32 ∨ i = 34 ∨ i = 36 ∨ i = 38 ∨ i = 42 ∨ i = 44 ∨ i = 48 ∨ i = 52 ∨ i = 54 ∨ i = 58 ∨ i = 60 ∨ i = 64 ∨ i = 66 ∨ i = 68 ∨ i = 70 ∨ i = 72 ∨ i = 76 ∨ i = 78 := by
  simpa [sites] using site

theorem fetch_extent : FetchExtentExpected := by
  intro i inside
  rcases allSites inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem decode_image (m : RAMMachine) (i : Nat) (site : i ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (_misa : m.regs.get? .misa = some 0x800000000014112d#64) :
    (decodeAt i).run m = .ok (decodedAt i) m := by
  rcases allSites site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)]
           | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, encdec_bop_backwards, ↓reduceIte]
     rfl)

theorem fetch_decode : FetchDecodeExpected := by
  intro mapping m pc i inside atPC aligned compressed landingPads misa image
  have fetched := fetch_from_mapping pc (halfword i) (halfword (i + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image m i inside compressed landingPads misa
  have made : some (decodedAt i) = expandedAt i := by
    rcases allSites inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have mapped : (some <$> decodeAt i).run m = .ok (some (decodedAt i)) m := by
    simp only [run_map, decoded]
  rw [← made, ← mapped]
  unfold fetchDecode decodeAt
  rw [run_bind, fetched]
  by_cases h : isRVC (halfword i) = true
  · simp only [h, if_true, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword i)).run m <;> rfl
  · simp only [h, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (i + 2) ++ halfword i)).run m <;> rfl

end Quic.SigalgsOk.RISCV64
