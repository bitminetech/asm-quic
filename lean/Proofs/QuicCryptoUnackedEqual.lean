import Expected.QuicCryptoUnackedContract

namespace Quic.CryptoUnacked

open Baseline
open Quic.Put24.Contract (LoadPreserved)

theorem loading (p : Quic.Put24.Contract.Profile) : LoadPreserved p := by
  intro l
  rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
  ac_rfl

theorem baseline {p : Quic.Put24.Contract.Profile} (m : Model p)
    (result : Across m fun l s _ t => Committed m (m.key l s) s t)
    (access : Across m fun l s es _ => Borrowed p m.codeSize m.callerSize (m.key l s) (m.outside s) ∧
      ∀ a ∈ es, Allowed p m.codeSize (m.key l s) a)
    (abi : Across m fun l s _ t => m.abi l s t)
    (existence : ∀ l s, m.entry l s → ∃ es t, m.run l s es t)
    (bound : Across m fun l s es _ => es.length ≤ workBound (m.key l s).layout.count)
    (trace : Pair m Eq)
    (effects : Across m fun _ s _ t => m.effects s t) :
    Equal (requirements m) := by
  have ok : (requirements m).referenceStatus := fun l s es t h r => (result l s es t h r).1
  have cap : (requirements m).sufficientCapacity := fun l s es t h r => by
    change m.status t ≠ (1 : Address)
    rw [ok l s es t h r]
    decide
  have output : (requirements m).referenceOutput := fun l s es t h r => (result l s es t h r).2.1
  have rollback : (requirements m).rollback := fun l s es t h r failure =>
    False.elim (failure (ok l s es t h r))
  have footprint : (requirements m).memoryBounds := fun l s es t h r =>
    ⟨(access l s es t h r).1, (result l s es t h r).2.2, (access l s es t h r).2⟩
  have timing : (requirements m).timingModel := by
    intro charge l l' s s' es es' t t' h h' r r' same
    rw [trace l l' s s' es es' t t' h h' r r' same]
  have execution : (requirements m).terminationAndBounds := ⟨existence, bound⟩
  exact ⟨ok, cap, output, output, rollback, result, footprint, ⟨footprint, effects⟩,
    ⟨execution,effects⟩, effects, effects, effects, effects, effects,
    ⟨loading p, abi⟩, ⟨footprint,effects⟩, effects, execution, ⟨execution,effects⟩,
    result, trace, trace, timing, result, timing, effects, ⟨rollback,effects⟩, effects, effects⟩

end Quic.CryptoUnacked
