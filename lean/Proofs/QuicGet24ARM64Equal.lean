import Requirements.QuicGet24ARM64Equal
import Proofs.QuicGet24ARM64

namespace Quic.Get24.ARM64

open Arm64

private def callEffect (base : BitVec 64) (s : State) (e : EqualEntry base s) :=
  fetched_effect base s e.image e.running e.pc e.read0 e.read1 e.read2 e.writable e.outputCode

private def traceEffect (base : BitVec 64) (s : State) (e : EqualEntry base s) :=
  modeledTrace_fixed base s e.image e.running e.pc e.read0 e.read1 e.read2 e.writable e.outputCode

theorem statusGuarantee : StatusGuarantee := by
  intro base s e
  have h := callEffect base s e
  exact ⟨h.2.2.1, h.2.2.2.2.2⟩

theorem referenceGuarantee : ReferenceGuarantee := by
  intro base s e
  have h := callEffect base s e
  have mem := h.2.1
  change (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1)) (referenceValue s) at mem
  rw [mem, read64_write64]

theorem priorIndependent : PriorIndependent := by
  intro b c s t hs ht same
  rw [referenceGuarantee b s hs, referenceGuarantee c t ht, same]

theorem exactEffect : ExactEffect := by
  intro base s e
  have h := callEffect base s e
  exact ⟨h.2.1, decoded_ambient base s e.read0 e.read1 e.read2 e.writable⟩

theorem accessAndFrame : AccessAndFrame := by
  intro base s e
  refine ⟨traceEffect base s e, ?_⟩
  intro address outside
  have h := callEffect base s e
  rw [h.2.1]
  exact write64_frame s.mem (s.readReg64 (.gpr 1)) address _ outside

theorem callGuarantee : CallGuarantee := by
  intro base s e
  have h := callEffect base s e
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_,
    decoded_ambient base s e.read0 e.read1 e.read2 e.writable⟩
  intro i i0 i2 i3 i4
  exact decoded_register_frame base s i e.read0 e.read1 e.read2 e.writable i0 i2 i3 i4

theorem nineFetchedSteps : NineFetchedSteps := by
  intro base s e
  exact counted_replay_conditional base s
    (ready_from_entry base s e.image e.running e.pc e.read0 e.read1 e.read2 e.writable e.outputCode)

theorem publicTrace : PublicTrace := by
  intro base s t hs ht hp ho
  constructor
  · rw [traceEffect base s hs, traceEffect base t ht, hp, ho]
  · simp [modeledTrace]

theorem traceCoverage : TraceCoverage := by
  intro base s e
  exact ⟨traceEffect base s e, by simp [modeledTrace]⟩

/-- Candidate for the separately fixed ARM64 baseline statement. -/
theorem equal_candidate : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, nineFetchedSteps, nineFetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.Get24.ARM64
