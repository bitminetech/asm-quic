import Expected.QuicSetLossTimerRFCARM64Fetch
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def FlightGateExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 79 →
    s.mem.canRead (ptr s 22 + spaceFlightOffset) 8 = true →
    ∃ t, Retired (program base) s
      [(addr base 79, [(ptr s 22 + spaceFlightOffset, 8)], []), (addr base 80, [], [])] t ∧
      t.pc = addr base
        (if s.mem.read64 (ptr s 22 + spaceFlightOffset) = 0 then 81 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
