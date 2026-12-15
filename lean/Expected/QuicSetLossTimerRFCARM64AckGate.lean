import Expected.QuicSetLossTimerRFCARM64Fetch
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def ackAddress (s : State) : Word := spaceBase (ptr s 19) .handshake + handshakeAckOffset

def AckGateExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 86 →
    s.mem.canRead (ackAddress s) 8 = true →
    ∃ t, Retired (program base) s
      [(addr base 86, [(ackAddress s, 8)], []), (addr base 87, [], []), (addr base 88, [], [])] t ∧
      t.pc = addr base (if s.mem.read64 (ackAddress s) = unset then 89 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
