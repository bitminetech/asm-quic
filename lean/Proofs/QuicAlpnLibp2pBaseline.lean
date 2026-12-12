import Expected.QuicAlpnLibp2pBaseline

namespace Quic.AlpnLibp2p

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m)
    (abi : Results m fun l s _ t => m.abi l s t)
    (bounded : Bounded m) (trace : PublicTrace m) (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have capacity : Results m fun _ _ _ t => m.status t ≠ 1 := by
    intro l s events t h run
    rw [status l s events t h run]
    decide
  have rollback : Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s := by
    intro l s events t h run fail
    exact (fail (status l s events t h run)).elim
  have independent : Independent m := by
    intro l s events t l' s' events' t' h h' eq run run'
    have left := (output l s events t h run).1
    have right := (output l' s' events' t' h' run').1
    rw [← eq] at right ⊢
    exact left.trans right.symm
  have timing : PublicTiming m := by
    intro charge l s events t l' s' events' t' h h' eq run run'
    rw [trace l s events t h run, trace l' s' events' t' h' run', eq]
  have referenceStatus : Results m fun l s _ t => m.status t = (reference (m.key l s).bytes).1 :=
    status
  exact ⟨referenceStatus, capacity, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, trace, trace, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

end Quic.AlpnLibp2p
