import Models.QuicDerDigitsRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.DerDigits.RISCV64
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


private theorem executableFeatures (s : RAMMachine)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
      (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  have mul : (currentlyEnabled .Ext_M).run s = .ok true s := by
    simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  refine ⟨mul, ?_⟩
  simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
  rw [show (hartSupports .Ext_Zmmul ||
    (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

private theorem decodeMul (s : RAMMachine) (i : BitVec 3)
    (known : i = 0 ∨ i = 3) :
    (encdec_mul_op_backwards i).run s =
      .ok (if i = 0 then ⟨.Low, .Signed, .Signed⟩ else ⟨.High, .Unsigned, .Unsigned⟩) s := by
  rcases known with rfl | rfl <;> rfl


set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem image_partition : ImagePartitionExpected := by
  unfold ImagePartitionExpected
  decide +kernel

theorem decode_image : DecodeExpected := by
  intro m offset inImage compressed landingPads misa
  obtain ⟨mul, zmmul⟩ := executableFeatures m misa
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)] | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, encdec_bop_backwards, mul, zmmul,
       show Sail.BitVec.extractLsb (halfword (22 + 2) ++ halfword 22) 14 12 = (0 : BitVec 3) by decide,
       decodeMul m 0 (Or.inl rfl), ↓reduceIte]
     rfl)

theorem fetch_extent : FetchExtentExpected := by
  intro offset inImage
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem fetch_decode : FetchDecodeExpected := by
  intro mapping m pc offset inside atPC aligned compressed landingPads misa image
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image m offset inside compressed landingPads misa
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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

end Quic.DerDigits.RISCV64
