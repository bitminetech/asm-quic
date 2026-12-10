import Requirements.QuicPut24ARM64Equal
import Proofs.QuicPut24ARM64Contract

namespace Quic.Put24.ARM64
open Arm64

theorem equal : EqualExpected := by
  have status : StatusGuarantee := by
    intro base s entry
    obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
    exact (whole_call base s readable w0 w1 w2).2.1
  have ref : ReferenceGuarantee := machine_contract.reference
  have independent : PriorIndependent := machine_contract.independentOutput
  have effects : ExactAndEffectFree := by
    intro base s entry
    exact ⟨expectedState_eq base s entry, machine_contract.externalTrace base s entry⟩
  have access : AccessAndFrame := by
    intro base s entry
    exact ⟨machine_contract.accessGrants base s entry,
      machine_contract.memoryFrame base s entry, machine_contract.projection base s⟩
  have call : CallGuarantee := by
    intro base s entry
    obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
    obtain ⟨_, status, pc, sp, state, regs⟩ := whole_call base s readable w0 w1 w2
    exact ⟨status, pc, sp, state.trans entry.running, regs⟩
  have steps : EightSteps := machine_contract.execution
  have trace : PublicTrace := machine_contract.tracePublic
  have coverage : InstructionCoverage := by
    intro base s
    exact (machine_contract.projection base s).2
  exact ⟨status, status, ref, independent, status, effects, access,
    effects, effects, effects, effects, effects, effects, effects,
    call, access, effects, steps, steps, trace, trace, trace, coverage,
    ref, coverage, effects, effects, effects, effects⟩

end Quic.Put24.ARM64
