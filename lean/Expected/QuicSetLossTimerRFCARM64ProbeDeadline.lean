import Expected.QuicSetLossTimerRFCARM64PeriodReturn
import Expected.QuicSetLossTimerRFCARM64Origin

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def computedDeadlineTrace (path : ProbeCall) (base : Word) (origin period : Word) : List Event :=
  let k := path.addition
  let plain := fun n => (addr base n, [], [])
  let carry := 2^64 ≤ origin.toNat + period.toNat
  [plain k, plain (k + 1)] ++ (if carry then [] else [plain (k + 2), plain (k + 3)]) ++
    (if carry ∨ origin + period = unset then [plain (k + 4)] else [])

def ProbeDeadlineExpected : Prop :=
  ∀ (path : ProbeCall) base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base path.resume → s.spAligned = true →
    (ptr s 0 = 0 → s.mem.canRead (s.sp + 56) 8 = true) →
    (path = .antiDeadlock → s.mem.canRead (s.sp + 64) 8 = true) →
    s.mem.canRead (originAddress path s) 8 = true →
    let origin := s.mem.read64 (originAddress path s)
    let period := selectedPeriod s
    ∃ t, Retired (program base) s
      (periodReturnTrace path base s ++ originTrace path base s ++
        computedDeadlineTrace path base origin period) t ∧
      t.pc = addr base (path.addition+5) ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 9 = deadline origin period.toNat ∧ ptr t 0 = period ∧
      (∀ reg : BitVec 5, reg ≠ 0#5 → reg ≠ 9#5 → ptr t reg = ptr s reg)

end Quic.SetLossTimer.RFC9002.ARM64
