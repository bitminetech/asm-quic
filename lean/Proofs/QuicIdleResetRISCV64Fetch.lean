import Expected.QuicIdleResetRISCV64Fetch
import Proofs.QuicIdleResetRISCV64Decode

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem joinHalves (word : BitVec 32) : BitVec.append (highHalf word) (lowHalf word) = word := by
  unfold highHalf lowHalf
  bv_decide

private theorem baseWords : ∀ row ∈ words, isRVC (lowHalf row.1) = false := by
  decide +kernel

theorem fetched_word : FetchExpected := by
  intro map s after base j row dest event member pc aligned grant compressed features obs effect next
  have belongs : row ∈ words := List.mem_of_getElem? member
  have fetchRun := fetch_from_mapping _ _ _ pc aligned compressed (initialFetchGranules_to_fetchGranules grant)
  have fullWord : highHalf row.1 +++ lowHalf row.1 = row.1 := joinHalves row.1
  simp only [baseWords row belongs, Bool.false_eq_true, if_false, fullWord] at fetchRun
  have decodeRun := linked_words_decode.2 s features row belongs
  have retired := retire_base (after := after) execute row.1 row.2 (address base (4 * j)) dest pc fetchRun decodeRun
  have advance : address base (4 * j) + 4#64 = address base (4 * j + 4) := by
    unfold address
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [advance] at retired
  exact .next ⟨row.1, fetchRun, decodeRun⟩ obs (retired effect next) (.done _)

end Quic.IdleReset.RISCV64
