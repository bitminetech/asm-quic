import Expected.QuicCloseTimerX86_64Call
import Proofs.QuicCloseTimerX86_64Prefix
import Proofs.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.CloseTimer.X86_64
open X86

theorem through_call_equal : ThroughCallExpected := by
  intro base s r w x entry
  obtain ⟨initial, fetched, memory, _, output, stack, ready, io, inputs, address, nonvolatile, ambient⟩ :=
    prefix_equal base s r w x entry
  obtain ⟨ret, leaf, leafMemory, returned, shorter⟩ :=
    Quic.PTOPeriodUncapped.X86_64.equal (ptoBase base) initial r w x ready io
  obtain ⟨status, sp, pc, live, keep, surround⟩ := returned
  have memoryEq : ret.mem = throughCallMemory base s := by
    rw [leafMemory]
    unfold Quic.PTOPeriodUncapped.X86_64.referenceMemory throughCallMemory
    rw [inputs, output, memory]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 <;> rfl
  refine ⟨initial, ret, _, fetched, leaf, rfl, inputs, pc.trans address, ?_, live, ?_, memoryEq,
    keep.trans nonvolatile, surround.trans ambient, ?_⟩
  · simpa only [stack] using sp
  · simpa only [inputs] using status
  · rw [List.length_append]
    change 8 + (Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial).length ≤ 38
    omega

#print axioms Quic.CloseTimer.X86_64.through_call_equal

end Quic.CloseTimer.X86_64
