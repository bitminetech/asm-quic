import Expected.QuicGet24ARM64Baseline
import Proofs.QuicGet24Contract
import Proofs.QuicGet24ARM64Equal

namespace Quic.Get24.ARM64

open Arm64 Contract

private theorem trace (os : OS) : All os (Trace os) := by
  intro load s entry
  rw [Trace, (accessAndFrame _ _ entry.machine).1]
  cases os <;> simp [expectedTrace, fetches, OS.profile, publicKey, dataAccesses, Profile.stack]

private theorem step_unique {base : BitVec 64} {s a b : State}
    (h : Step (program base) s a) (k : Step (program base) s b) : a = b := by
  cases h <;> cases k <;> simp_all [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

private theorem counted_unique {base : BitVec 64} {s a b : State} {n : Nat}
    (h : CountedSteps (program base) n s a)
    (k : CountedSteps (program base) n s b) : a = b := by
  induction h generalizing b with
  | zero _ => cases k; rfl
  | next h _ ih =>
    cases k with
    | next k tail =>
      cases step_unique h k
      exact ih tail

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  unfold requirementsFor
  apply equal_of_evidence
  · intro load s entry
    exact statusGuarantee _ _ entry.machine
  · intro load s entry
    rw [(statusGuarantee _ _ entry.machine).1]
    decide
  · exact referenceGuarantee
  · exact priorIndependent
  · intro load s entry
    dsimp only
    intro failure
    exact (failure (statusGuarantee _ _ entry.machine).1).elim
  · intro load s entry
    exact ⟨(exactEffect _ _ entry.machine).1, statusGuarantee _ _ entry.machine⟩
  · intro load s entry
    have bounded : Footprint os.profile (publicKey os load s) :=
      footprint_from_extents _ _ (by cases os <;> exact entry.machine.codeExtent)
        entry.machine.inputExtent entry.machine.outputExtent (by intro h; cases os <;> contradiction)
    exact ⟨bounded, trace os load s entry, (accessAndFrame _ _ entry.machine).2⟩
  · exact callGuarantee
  · intro load s entry
    have execution := nineFetchedSteps _ _ entry.machine
    cases os <;> exact ⟨execution, fun _ run => counted_unique run execution⟩
  · exact trace os
  · exact ⟨referenceGuarantee, exactEffect⟩
  · intro load s entry
    exact ⟨trace os load s entry, fun _ _ _ same => congrArg _ same⟩
  · exact (by decide +kernel : instructions.all ordinary = true)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Get24.ARM64
