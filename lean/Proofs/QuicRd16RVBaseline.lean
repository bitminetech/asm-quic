import Expected.QuicRd16RVBaseline
import Proofs.QuicRd16Contract
import Proofs.QuicRd16RISCV64

noncomputable section
namespace Quic.Rd16.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

private theorem fetchedUnique {base : Word} {s a b : RAMMachine} {left right : List TraceEvent}
    (ha : Fetched base s left a) (hb : Fetched base s right b) (len : left.length = right.length) : a = b := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ step _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases (EStateM.Result.ok.inj (step.symm.trans other)).2
      exact ih remaining (Nat.succ.inj len)

private theorem trace_eq (load : Load .linuxRV) (s : State) (entry : LoadedEntry load s) :
    Registered.trace .linuxRV (registered.publicKey load s) = expectedTrace s.context := by
  by_cases h : sufficient (available s.context) <;>
    simp [Registered.trace, registered, fetchSites, Profile.stack, expectedTrace, Public.enough, h, entry.atEntry]

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, run, mem, abi, _⟩ := quic_rd16.equal.referenceStatus s.context
    refine ⟨⟨s.context, t⟩, ⟨rfl, ?_⟩, ?_, ⟨abi, abi.1.trans (congrArg some entry.link)⟩, abi.2.1⟩
    · rwa [trace_eq _ _ entry, ← entry.atEntry, entry.initial]
    · simpa [registered, Machine.ref, referenceMemory, writeReference, decodeField, entry.initial] using mem
  · intro load s events a b first second
    obtain ⟨ac, ar⟩ := first
    obtain ⟨bc, br⟩ := second
    cases a
    cases b
    cases ac
    cases bc
    cases fetchedUnique ar br rfl
    rfl
  · intro load s entry
    apply footprint_of_extents
    · simpa [registered, ← entry.atEntry, textSize] using entry.textExtent
    · exact s.context.countExtent.2
    · intro enough
      apply fieldFits _ _ s.context.inputExtent.2
      exact of_decide_eq_true enough
    · exact s.context.outputExtent.2
    · intro h
      contradiction

end Quic.Rd16.RISCV64
