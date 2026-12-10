import Expected.QuicPut16X86Baseline
import Proofs.QuicPut16Contract
import Proofs.QuicPut16X86_64Equal
import Proofs.QuicPut16X86_64Trace

namespace Quic.Put16.X86_64

open X86 Contract

private theorem projection (os : OS) : All os (@Projected os) := by
  intro load s entry
  have observed := fetched_observations_match _ _ entry.machine
  cases os <;> exact ⟨congrArg Prod.fst observed, congrArg Prod.snd observed⟩

private theorem regFrame (base : Val) (s : Cpu) (entry : Entry base s) :
    stableRegs (final base s) = stableRegs s := by
  have body := body_effect s entry.live
  have same : (executeBody s).mem.readSize .q (executeBody s).regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
    rw [body.2.1, body.1]
    exact output_preserves_return _ _ _ _ entry.stackOutput
  have ret := return_effect (executeBody s) body.2.2 (by rw [same]; exact entry.target)
  change stableRegs (step ⟨.ret, 1⟩ (executeBody s)) = stableRegs s
  simp [stableRegs, ret.2.2.1, body.2.1]

private theorem exactEffect : ExactEffect :=
  fun base s entry => (fetched_effect base s entry).1

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  unfold requirementsFor
  apply equal_of_evidence
  · exact direct_target_after_slide _
  · exact equal.referenceStatus
  · intro load s entry
    rw [(equal.referenceStatus _ _ entry.machine).2.2.1]
    decide
  · exact equal.referenceOutput
  · exact equal.priorContentsIndependent
  · intro load s entry failure
    exact (failure ((equal.referenceStatus _ _ entry.machine).2.2.1)).elim
  · exact ⟨exactEffect, equal.referenceStatus⟩
  · refine ⟨equal.memoryBounds, ?_⟩
    intro load s entry
    apply footprint_from_extents
    · cases os <;> exact entry.machine.codeValid
    · exact entry.machine.inputValid
    · exact entry.machine.outputValid
    · intro _
      cases os <;> exact entry.machine.returnValid
  · refine ⟨equal.callingConvention, ?_⟩
    intro load s entry
    exact ⟨(equal.callingConvention _ _ entry.machine).1.trans entry.link, regFrame _ _ entry.machine⟩
  · exact equal.terminationAndBounds
  · exact ⟨projection os, equal.publicControlAndAddresses⟩
  · exact ⟨equal.referenceOutput, exactEffect⟩
  · intro load s entry
    exact ⟨projection os load s entry, fun _ _ _ same => congrArg _ same⟩
  · exact (by decide +kernel : instructions.all ordinary = true)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Put16.X86_64
