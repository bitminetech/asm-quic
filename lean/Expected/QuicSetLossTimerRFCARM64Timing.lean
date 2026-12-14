import Expected.QuicSetLossTimerRFCARM64Execution

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (ptr)

def TimerTimingExpected : Prop :=
  ∀ base s, let trace := beforeCommit base s ++ commitTail base s
    trace.length ≤ 365 ∧
    ∀ other, s.sp = other.sp → ptr s 0 = ptr other 0 → ptr s 1 = ptr other 1 →
      inputsAt s.mem.read64 (ptr s 0) (ptr s 1) =
        inputsAt other.mem.read64 (ptr other 0) (ptr other 1) →
      trace = beforeCommit base other ++ commitTail base other

end Quic.SetLossTimer.RFC9002.ARM64
