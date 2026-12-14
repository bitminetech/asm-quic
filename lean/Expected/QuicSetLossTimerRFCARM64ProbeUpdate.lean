import Expected.QuicSetLossTimerRFCARM64Deadline

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def ProbeUpdateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 72 → (ptr s 20).toNat < 3 →
    ∃ t, Retired (program base) s ([72, 73, 74, 75, 76].map fun n => (addr base n, [], [])) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 41 else 77) ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 21 = earlier (ptr s 9) (ptr s 21) ∧ ptr t 20 = ptr s 20 + 1 ∧
      ∀ reg : BitVec 5, reg ≠ 20 → reg ≠ 21 → ptr t reg = ptr s reg

def ProbeNextExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 74 → (ptr s 20).toNat < 3 →
    ∃ t, Retired (program base) s ([74, 75, 76].map fun n => (addr base n, [], [])) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 41 else 77) ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 20 = ptr s 20 + 1 ∧
      ∀ reg : BitVec 5, reg ≠ 20 → ptr t reg = ptr s reg

def AntiDeadlockUpdateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 106 →
      Retired (program base) s [(addr base 106, [], [])]
        ((s.writeReg64 (.gpr 21) (ptr s 9)).setPC (addr base 107))

end Quic.SetLossTimer.RFC9002.ARM64
