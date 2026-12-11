import Expected.QuicSetLossTimerARM64PeriodCall

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def ProbeCall.addition : ProbeCall → Nat
  | .inFlight => 53
  | .antiDeadlock => 82

def DeadlineExpected : Prop :=
  ∀ (path : ProbeCall) base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base path.addition →
    let i := path.addition
    let origin := ptr s 9
    let period := ptr s 0
    let carry := 2^64 ≤ origin.toNat + period.toNat
    let sentinel := origin + period = unset
    let plain := fun n => (addr base n, [], [])
    let trace := [plain i, plain (i + 1)] ++
      (if carry then [] else [plain (i + 2), plain (i + 3)]) ++
      (if carry ∨ sentinel then [plain (i + 4)] else [])
    ∃ t, Fetched (program base) s trace t ∧
      t.pc = addr base (i+5) ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 9 = deadline origin period.toNat ∧
      ∀ reg : BitVec 5, reg ≠ 9 → ptr t reg = ptr s reg

end Quic.SetLossTimer.ARM64
