import Expected.QuicSetLossTimerRFCARM64Bytes
import Expected.QuicSetLossTimerRFCARM64Access

namespace Quic.SetLossTimer.RFC9002.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (ptr)

def TimerObservedExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    ∀ lease : MemoryLease (frame s) (ptr s 0) (ptr s 1),
    let r := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
    let timer := ptr s 0 + lossTimerOffset
    let events := beforeCommit base s ++ commitTail base s
    ∃ (m : Memory) (t : State), LinkedFetched base s events t ∧ events.length ≤ 365 ∧
      (∀ e ∈ events, BoundedEvent (frame s) (ptr s 0) (ptr s 1) e ∧ AccessWithin lease e) ∧
      t.mem = m.write64 timer (reference r).2 ∧ t.mem.read64 timer = (reference r).2 ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧
      (∀ a, outsideBytes (frame s) a 80 → m.cells a = s.mem.cells a) ∧
      (∀ a, outsideBytes (frame s) a 80 → outsideBytes timer a 8 → t.mem.cells a = s.mem.cells a) ∧
      (∀ i < 8, m.cells (timer + BitVec.ofNat 64 i) = s.mem.cells (timer + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.cells (ptr s 1 + BitVec.ofNat 64 i) = s.mem.cells (ptr s 1 + BitVec.ofNat 64 i)) ∧
      (∀ other, s.sp = other.sp → ptr s 0 = ptr other 0 → ptr s 1 = ptr other 1 →
        r = inputsAt other.mem.read64 (ptr other 0) (ptr other 1) →
        events = beforeCommit base other ++ commitTail base other)

end Quic.SetLossTimer.RFC9002.ARM64
