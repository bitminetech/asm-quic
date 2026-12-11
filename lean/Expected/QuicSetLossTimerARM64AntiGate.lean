import Expected.QuicSetLossTimerARM64Eligibility

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def serverAddress (s : State) : Word := ptr s 19 + 16

def antiEligible (s : State) : Prop :=
  ptr s 21 = unset ∧ s.mem.read64 (serverAddress s) = 0#64 ∧
    s.mem.read64 (probeFlagsAddress s) &&& 8#64 = 0#64

instance (s : State) : Decidable (antiEligible s) := by unfold antiEligible; infer_instance

def antiGateTrace (base : Word) (s : State) : List Event :=
  [(addr base 63, [], []), (addr base 64, [], [])] ++
    if ptr s 21 ≠ unset then [] else
      [(addr base 65, [(serverAddress s, 8)], []), (addr base 66, [], [])] ++
        if s.mem.read64 (serverAddress s) ≠ 0#64 then [] else
          [(addr base 67, [(probeFlagsAddress s, 8)], []), (addr base 68, [], []),
            (addr base 69, [], [])] ++
            if antiEligible s then [(addr base 70, [], []), (addr base 71, [], [])] else []

def AntiGateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running → s.pc = addr base 63 →
    (ptr s 21 = unset → s.mem.canRead (serverAddress s) 8 = true) →
    (ptr s 21 = unset → s.mem.read64 (serverAddress s) = 0#64 →
      s.mem.canRead (probeFlagsAddress s) 8 = true) →
    ∃ t, Fetched (program base) s (antiGateTrace base s) t ∧
      t.pc = addr base (if antiEligible s then 72 else 88) ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧
      (∀ reg : BitVec 5, reg ≠ 0#5 → reg ≠ 1#5 → reg ≠ 9#5 → ptr t reg = ptr s reg) ∧
      (antiEligible s → ptr t 0 = ptr s 19 ∧ ptr t 1 = 0)

end Quic.SetLossTimer.ARM64
