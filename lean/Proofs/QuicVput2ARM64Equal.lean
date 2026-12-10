import Requirements.QuicVput2ARM64Equal
import Proofs.QuicVput2ARM64Trace

namespace Quic.Vput2.ARM64
open Arm64

theorem equal : EqualExpected := by
  have status : StatusGuarantee := by
    intro base s entry
    obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
    exact (whole_call base s readable w0 w1).2.1
  have ref : ReferenceGuarantee := by
    intro base s value bound entry input
    exact entry_reference base s value bound entry input
  have effects : ExactAndEffectFree := by
    intro base s entry
    exact ⟨expectedState_eq base s entry, no_effect_trace base s entry⟩
  have access : AccessAndFrame := by
    intro base s entry
    obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
    exact ⟨access_grants base s entry,
      fun a d0 d1 => whole_call_frame base s a readable w0 w1 d0 d1,
      instruction_projection base s, instruction_projection_complete base s⟩
  have call : CallGuarantee := by
    intro base s entry
    obtain ⟨readable, w0, w1⟩ := entry_grants base s entry
    obtain ⟨_, status, pc, sp, state, regs⟩ := whole_call base s readable w0 w1
    exact ⟨status, pc, sp, state.trans entry.running, regs⟩
  have steps : SevenSteps := by
    intro base s entry
    exact ⟨execute base s, entry_replay base s entry, expectedState_eq base s entry⟩
  have trace : PublicTrace := observations_public
  have coverage : InstructionCoverage := instruction_projection_complete
  exact ⟨status, status, ref, ref, status, effects, access,
    effects, effects, effects, effects, effects, effects, effects,
    call, access, effects, steps, steps, trace, trace, trace, coverage,
    ref, coverage, effects, effects, effects, effects⟩

end Quic.Vput2.ARM64
