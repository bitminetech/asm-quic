import Expected.QuicCheckAddrContract

namespace Quic.CheckAddr.Registered

open Quic.Baseline Quic.Put24.Contract

theorem equal_of_execution {p : Profile} (m : Machine p)
    (execute : m.Execution)
    (status : m.All fun _ _ _ t => m.status t = some 0)
    (output : m.All fun _ s _ t => m.Output s t)
    (access : m.All fun load s events _ => m.Access load s events)
    (returned : m.All fun load s _ t => m.returned load s t)
    (trace : m.Trace) : Equal m.Requirements := by
  have loaded : LoadPreserved p := by
    intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    ac_rfl
  have independent : m.All fun _ s _ t => ∀ v, m.word s = v →
      ∀ i, i < 8 → m.outputByte s t i = some ((v >>> (8 * i)).setWidth 8) := by
    intro l s es t e stepped v hv i hi
    rw [← hv]
    exact (output l s es t e stepped).2 i hi
  have committed : m.All fun _ s _ t => m.status t = some 0 ∧ m.Output s t :=
    fun l s es t e stepped => ⟨status l s es t e stepped, output l s es t e stepped⟩
  have rollback : m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s :=
    fun l s es t e stepped h => (h (status l s es t e stepped)).elim
  have timing : m.Requirements.timingModel := by
    intro model env l s other es alternate t u e alternateEntry run alternateRun key
    obtain ⟨same, _⟩ := trace l s other es alternate t u e alternateEntry run alternateRun key
    rw [same]
  exact ⟨status, status, output, independent, rollback, committed,
    access, ⟨access, access⟩, ⟨execute, access⟩, access, access, access, access, access,
    ⟨loaded, returned⟩, ⟨access, access⟩, access, execute, ⟨execute, access⟩, committed,
    trace, trace, timing, committed, timing, access, ⟨rollback, access⟩, access, access⟩

end Quic.CheckAddr.Registered
