import Proofs.QuicPhaseStartARM64Prefix
import Proofs.QuicPTOPeriodUncappedARM64Equal

namespace Quic.PhaseStart.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (ptr)

theorem through_call_equal : ThroughCallExpected := by
  intro base s e
  obtain ⟨initial, entryTrace, memory, stack, conn, space, out, _, link, callEntry, inputs⟩ :=
    prefix_equal base s e
  obtain ⟨ret, leafTrace, leafMemory, leafReturn, steps⟩ :=
    Quic.PTOPeriodUncapped.ARM64.equal (ptoBase base) initial callEntry
  refine ⟨initial, ret, _, entryTrace, leafTrace, rfl, inputs, conn, space, out,
    leafReturn.1.trans link, leafReturn.2.1.trans stack, leafReturn.2.2.1, ?_, ?_, ?_⟩
  · rw [leafReturn.2.2.2.1, inputs]
  · rw [leafMemory]
    unfold Quic.PTOPeriodUncapped.ARM64.referenceMemory throughCallMemory
    rw [inputs, memory, out]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 <;> rfl
  · simp only [List.length_append, List.length_map, prefixTrace, List.length_cons, List.length_nil]
    omega

end Quic.PhaseStart.ARM64
