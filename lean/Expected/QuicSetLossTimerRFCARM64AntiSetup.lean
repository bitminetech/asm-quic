import Expected.QuicSetLossTimerRFCARM64AntiGate

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event)

def MinimumExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 77 →
    ∃ t, Retired (program base) s [(addr base 77, [], []), (addr base 78, [], [])] t ∧
      t.pc = addr base (if ptr s 21 = unset then 79 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ reg : BitVec 5, ptr t reg = ptr s reg

def AntiSetupExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 89 →
    ∃ t, Retired (program base) s [(addr base 89, [], []), (addr base 90, [], [])] t ∧
      t.pc = addr base 91 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ptr t 0 = ptr s 19 ∧ ptr t 1 = 0 ∧
      ∀ reg : BitVec 5, reg ≠ 0#5 → reg ≠ 1#5 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
