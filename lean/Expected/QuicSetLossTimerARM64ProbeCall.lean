import Expected.QuicSetLossTimerARM64ProbeDeadline

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)

structure ProbeCallEntry (path : ProbeCall) (base : Word) (s : State)
    extends PeriodCallEntry path base s where
  timerOutputCode : apart base (4 * words.length) (s.sp + 56) 8
  resultReadable : s.mem.canRead (s.sp + 56) 8 = true
  clockReadable : path = .antiDeadlock → s.mem.canRead (s.sp + 64) 8 = true
  originReadable : s.mem.canRead (originAddress path s) 8 = true
  originInput : apart (originAddress path s) 8 (s.sp + 48) 8
  originOutput : apart (originAddress path s) 8 (s.sp + 56) 8

def probePeriod (s : State) : Word := (Quic.PTOPeriod.result (periodInputs s)).2.getD unset

def ProbeCallExpected : Prop :=
  ∀ path base s, ProbeCallEntry path base s →
    ∃ start ret t,
      Fetched (program base) s (periodCallTrace path base s) start ∧
      Quic.PTOPeriod.ARM64.inputs start = periodInputs s ∧
      Quic.PTOPeriod.ARM64.Fetched (Quic.PTOPeriod.ARM64.program (ptoBase base)) start
        (Quic.PTOPeriod.ARM64.fullTrace (ptoBase base) start) ret ∧
      Fetched (program base) ret
        (periodReturnTrace path base ret ++ originTrace path base ret ++
          computedDeadlineTrace path base (s.mem.read64 (originAddress path s)) (probePeriod s)) t ∧
      t.pc = addr base (path.addition + 5) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = periodCallMemory s ∧
      ptr t 9 = deadline (s.mem.read64 (originAddress path s)) (probePeriod s).toNat ∧
      (∀ reg : BitVec 5, 10 ≤ reg.toNat → reg ≠ 30 → ptr t reg = ptr s reg) ∧
      (Quic.PTOPeriod.ARM64.fullTrace (ptoBase base) start).length ≤ 29

end Quic.SetLossTimer.ARM64
