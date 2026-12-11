import Expected.QuicConnNewHistoryRV

noncomputable section
namespace Quic.ConnNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (s : RAMMachine) :
    ((a >>= k : SailM β).run s) = match a.run s with
    | .ok v s' => (k v).run s'
    | .error e s' => .error e s' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a s <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (s : RAMMachine) :
    ((f <$> a : SailM β).run s) = match a.run s with
    | .ok v s' => .ok (f v) s'
    | .error e s' => .error e s' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a s <;> rfl

private theorem run_pure {α : Type} (a : α) (s : RAMMachine) :
    (pure a : SailM α).run s = .ok a s := rfl

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem descriptor_decode : DecodeExpected := by
  intro s compressed landingPads i
  have inside := List.getElem_mem (l := descriptorSites) i.isLt
  generalize siteEq : descriptorSites[i.val] = site at inside ⊢
  simp only [descriptorSites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Encoding.decode
     first
     | change (encdec_backwards _).run s = _
       unfold encdec_backwards
     | change (encdec_compressed_backwards _).run s = _
       unfold encdec_compressed_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
       compressed, landingPads, pauseEnabled, ↓reduceIte]
     rfl)

end Quic.ConnNew.RISCV64
