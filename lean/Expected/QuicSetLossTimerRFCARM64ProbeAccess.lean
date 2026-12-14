import Expected.QuicSetLossTimerRFCARM64ProbeCall

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def PeriodAccessExpected : Prop :=
  ∀ path base s, PeriodCallEntry path base s →
    ∃ start ret,
      Retired (program base) s (periodCallTrace path base s) start ∧
      Quic.PTOPeriodUncapped.ARM64.inputs start = periodInputs s ∧
      PeriodRun base start
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start) ret ∧
      ret.pc = addr base path.resume ∧ ret.status = .Running ∧ ret.sp = s.sp ∧
      ret.mem = periodCallMemory s ∧ ptr ret 0 = (Quic.PTOPeriodUncapped.result (periodInputs s)).1 ∧
      (∀ i : BitVec 5, 7 ≤ i.toNat → i ≠ 30 → ptr ret i = ptr s i) ∧
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start).length ≤ 29 ∧
      ptr start 0 = ptr s 0 ∧ ptr start 1 = s.sp + 48 ∧ ptr start 2 = s.sp + 56

def ProbeAccessExpected : Prop :=
  ∀ path base s, ProbeCallEntry path base s →
    ∃ start ret t,
      Retired (program base) s (periodCallTrace path base s) start ∧
      Quic.PTOPeriodUncapped.ARM64.inputs start = periodInputs s ∧
      PeriodRun base start
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start) ret ∧
      Retired (program base) ret
        (periodReturnTrace path base ret ++ originTrace path base ret ++
          computedDeadlineTrace path base (s.mem.read64 (originAddress path s)) (probePeriod s)) t ∧
      t.pc = addr base (path.addition + 5) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = periodCallMemory s ∧
      ptr t 9 = deadline (s.mem.read64 (originAddress path s)) (probePeriod s).toNat ∧
      (∀ reg : BitVec 5, 10 ≤ reg.toNat → reg ≠ 30 → ptr t reg = ptr s reg) ∧
      (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start).length ≤ 29 ∧
      ptr start 0 = ptr s 0 ∧ ptr start 1 = s.sp + 48 ∧ ptr start 2 = s.sp + 56 ∧
      ret.sp = s.sp ∧ ptr ret 0 = (Quic.PTOPeriodUncapped.result (periodInputs s)).1 ∧
      originAddress path ret = originAddress path s

end Quic.SetLossTimer.RFC9002.ARM64
