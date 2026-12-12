import Expected.QuicDerSigPutBaseline

namespace Quic.DerSigPut

open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m) (exactTrace : TraceCorrect m)
    (callees : CallPreconditions m) (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t es h run failed => (failed (status l s t es h run)).elim
  have independent : Independent m := by
    intro l s t l' s' t' es es' h h' eq run run'
    obtain ⟨_, _, word, bytes, _⟩ := output l s t es h run
    obtain ⟨_, _, word', bytes', _⟩ := output l' s' t' es' h' run'
    rw [← eq] at word' bytes'
    exact ⟨word.trans word'.symm, bytes.trans bytes'.symm⟩
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s trace t h run).trans <| (congrArg m.exactTrace eq).trans <|
      (exactTrace l' s' trace' t' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  have capacity : Results m fun _ _ t => m.status t ≠ 1 := by
    intro l s t es entry runs
    rw [status l s t es entry runs]
    decide
  exact ⟨status, capacity, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal, internal,
    internal, callees, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, ⟨exactTrace, traceEqual⟩, ⟨exactTrace, traceEqual⟩,
    timing, output, timing, internal, ⟨rollback, internal⟩, internal, ⟨callees, internal⟩⟩

end Quic.DerSigPut
