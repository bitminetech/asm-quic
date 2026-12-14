import Expected.QuicSetLossTimerRFCARM64Fetch
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def CreditRunExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 30 →
    s.mem.canRead (ptr s 19 + receiveOffset) 8 = true →
    s.mem.canRead (ptr s 19 + transmitOffset) 8 = true →
    let rx := s.mem.read64 (ptr s 19 + receiveOffset)
    let tx := s.mem.read64 (ptr s 19 + transmitOffset)
    ∃ t, Retired (program base) s
      ((List.range 10).map fun i => (addr base (i + 30),
        if i = 0 then [(ptr s 19 + receiveOffset, 8)]
        else if i = 4 then [(ptr s 19 + transmitOffset, 8)] else [], [])) t ∧
      t.pc = addr base (if 3 * rx.toNat < tx.toNat + datagramSize then 107 else 40) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg < 9 ∨ 13 < reg → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
