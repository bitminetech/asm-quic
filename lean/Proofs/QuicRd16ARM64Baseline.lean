import Expected.QuicRd16ARM64Baseline
import Proofs.QuicRd16Contract
import Proofs.QuicRd16ARM64

namespace Quic.Rd16.ARM64

open Arm64 Quic.Put24.Contract Registered

private theorem fetchedUnique {prog : Program} {s a b : State} {left right : List Quic.Rd16.TraceEvent}
    (ha : Fetched prog s left a) (hb : Fetched prog s right b) (len : left.length = right.length) : a = b := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      exact ih remaining (Nat.succ.inj len)

private theorem trace_eq (os : OS) (load : Load os.profile) (s : State) :
    Registered.trace os.profile ((registered os).publicKey load s) = expectedTrace load.actualEntry s := by
  by_cases h : sufficient (available s) <;> cases os <;>
    simp [Registered.trace, registered, fetchSites, OS.profile, Profile.stack, expectedTrace, Public.enough, h]

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, run, mem, abi, _⟩ := quic_rd16.equal.referenceStatus load.actualEntry s entry.core
    refine ⟨t, ?_, mem, ⟨abi, abi.1.trans entry.link⟩, congrArg some abi.2.2.2.1⟩
    rw [trace_eq]
    exact run
  · intro load s events a b first second
    exact fetchedUnique first second rfl
  · intro load s entry
    apply footprint_of_extents
    · cases os <;> exact entry.core.code
    · exact entry.core.count.2
    · intro enough
      apply fieldFits _ _ entry.core.wire.2
      exact of_decide_eq_true enough
    · exact entry.core.out.2
    · intro h
      cases os <;> contradiction

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Rd16.ARM64
