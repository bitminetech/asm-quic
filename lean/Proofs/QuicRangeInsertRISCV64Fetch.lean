import Expected.QuicRangeInsertRISCV64Fetch
import Proofs.QuicRangeInsertRISCV64Decode
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem fetch_decode : FetchDecodeExpected := by
  intro mapping m pc offset inside atPC aligned compressed landingPads image
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image m offset inside compressed landingPads
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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

end Quic.RangeInsert.RISCV64
