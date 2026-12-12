import Expected.QuicRxLimitsRISCV64Baseline
import Proofs.QuicRxLimitsRISCV64Decode
import Proofs.RISCV64LinuxRAM
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem fetch_decode (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat)
    (inside : offset ∈ sites) (atPC : m.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (granules : InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2))) :
    fetchDecode.run m = .ok (expandedAt offset) m := by
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨granules.word, granules.low, granules.upper⟩
  have decoded := decode_image m offset inside compressed landingPads
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, ← existsInstruction]
  have lifted : ((some <$> decodeAt offset).run m) = .ok (some (expandedAt offset).get!) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeAt
  by_cases hc : isRVC (halfword offset) = true
  · simp only [hc, if_pos, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword offset)).run m <;> rfl
  · simp only [hc, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (offset + 2) ++ halfword offset)).run m <;> rfl

end Quic.RxLimits.RISCV64
