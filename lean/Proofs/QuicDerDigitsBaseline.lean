import Expected.QuicDerDigitsBaseline

namespace Quic.DerDigits
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem bytesLength (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
    (exactTrace : ∀ l s t trace, m.entry l s → m.run l s trace t → trace = m.trace (m.key l s))
    (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t h run failed => False.elim (failed (status l s t h run))
  have independent : Independent m := by
    intro l s t l' s' t' h h' eq run run'
    exact (output l s t h run).1.trans <| (congrArg (fun p => (reference p.bytes).2) eq).trans <|
      (output l' s' t' h' run').1.symm
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s t trace h run).trans <| (congrArg m.trace eq).trans <|
      (exactTrace l' s' t' trace' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  exact ⟨status, status, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, traceEqual, traceEqual, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

end Quic.DerDigits
