import Proofs.QuicIdleResetARM64Call
import Proofs.QuicPTOPeriodUncappedARM64Equal

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (ptr)

theorem through_call : ThroughCallExpected := by
  intro base s e active
  obtain ⟨initial, call⟩ := prepare_call base s e active
  have prepared := call
  obtain ⟨_, entry, words, before, _, _, out, savedSP, _, link, saved⟩ := call
  obtain ⟨t, trace, written, returned, bound⟩ :=
    Quic.PTOPeriodUncapped.ARM64.equal (ptoBase base) initial entry
  obtain ⟨pc, sp, running, status, retained, ambient⟩ := returned
  refine ⟨initial, t, prepared, trace, pc.trans link, running, sp.trans savedSP, ?_, ?_, ?_, ?_, bound⟩
  · simpa only [words] using status
  · rw [written]
    unfold Quic.PTOPeriodUncapped.ARM64.referenceMemory returnedMemory
    rw [words, out, before]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2 <;> rfl
  · intro r n h29 h30
    exact (retained r (by omega)).trans (saved r n h29 h30)
  · unfold frame
    rw [ambient]

end Quic.IdleReset.ARM64
