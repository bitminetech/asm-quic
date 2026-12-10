import Requirements.QuicGet24RISCV64Equal
import Proofs.QuicGet24RISCV64Call

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem execution_candidate : Execution := by
  intro c
  exact retire_call_from_entry c.p c.input c.output c.mapping c.footprint c.scope
    c.platform c.wordPlatform c.separate c.entry

theorem reference_candidate : ReferenceGuarantee := by
  intro c i hi
  have h := call10_output c.p i hi
  unfold outputByte referenceWord
  rw [h]
  rfl

theorem prior_candidate : PriorIndependent := by
  intro a b same i hi
  rw [reference_candidate a i hi, reference_candidate b i hi, same]

theorem frame_candidate : FrameGuarantee := by
  intro c index outside
  exact call10_memory_frame c.p index outside

theorem call_candidate : CallGuarantee := by
  intro c
  have h := call10_return_status c.p
  exact ⟨h.2, h.1, call10_register_frame c.p⟩

theorem public_candidate : PublicTrace := by
  intro a b h
  simp [observations, h.1, h.2.1, h.2.2]

theorem coverage_candidate : Coverage := by
  unfold Coverage bytes offsets
  decide +kernel

/-- Kernel-checked candidate relative to the separately reviewable entry,
platform and static observation assumptions. It is not a complete artifact or
full-dispatch correspondence claim. -/
theorem equal_candidate : EqualExpected := by
  exact ⟨call_candidate, frame_candidate, reference_candidate, prior_candidate,
    call_candidate, reference_candidate, frame_candidate, frame_candidate, frame_candidate,
    frame_candidate, frame_candidate, frame_candidate, frame_candidate, call_candidate,
    call_candidate, frame_candidate, execution_candidate, execution_candidate, execution_candidate,
    public_candidate, public_candidate, public_candidate, coverage_candidate, reference_candidate,
    coverage_candidate, frame_candidate, frame_candidate, frame_candidate, call_candidate⟩

end Quic.Get24.RISCV64
