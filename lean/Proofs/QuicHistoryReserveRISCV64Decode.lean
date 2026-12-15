import Models.QuicHistoryReserveRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.HistoryReserve.RVBody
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

theorem partition_equal : PartitionExpected := by
  unfold PartitionExpected
  decide +kernel

theorem decode_equal : DecodeExpected := by
  intro m site inImage compressed mul zmmul landingPads
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    (unfold decode
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, mul, landingPads, encdec_bop_backwards, ↓reduceIte]
     try rfl)
  have low : (encdec_mul_op_backwards (Sail.BitVec.extractLsb
      (halfword (194+2) ++ halfword 194) 14 12)).run m = .ok ⟨.Low,.Signed,.Signed⟩ m := rfl
  simp only [low,mul,zmmul,↓run_bind,↓run_pure,Bool.true_or,↓reduceIte]
  rfl

theorem fetch_equal : FetchExpected := by
  intro mapping m pc site inside atPC aligned compressed mul zmmul landingPads image
  have fetched := fetch_from_mapping pc (halfword site.offset) (halfword (site.offset+2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_equal m site inside compressed mul zmmul landingPads
  unfold fetchDecode
  rw [run_bind, fetched]
  have lifted : ((some <$> decode site.offset).run m) = .ok (some site.decoded) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decode
  by_cases hc : isRVC (halfword site.offset) = true
  · simp only [hc, if_pos, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword site.offset)).run m <;> rfl
  · simp only [hc, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (site.offset+2) ++ halfword site.offset)).run m <;> rfl

end Quic.HistoryReserve.RVBody
