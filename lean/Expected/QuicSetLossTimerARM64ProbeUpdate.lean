import Expected.QuicSetLossTimerARM64Deadline

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def ProbeUpdateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 58 → (ptr s 20).toNat < 3 →
    ∃ t, Fetched (program base) s ([58, 59, 60, 61, 62].map fun n => (addr base n, [], [])) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 27 else 63) ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 21 = earlier (ptr s 9) (ptr s 21) ∧ ptr t 20 = ptr s 20 + 1 ∧
      ∀ reg : BitVec 5, reg ≠ 20 → reg ≠ 21 → ptr t reg = ptr s reg

def ProbeNextExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 60 → (ptr s 20).toNat < 3 →
    ∃ t, Fetched (program base) s ([60, 61, 62].map fun n => (addr base n, [], [])) t ∧
      t.pc = addr base (if (ptr s 20).toNat < 2 then 27 else 63) ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 20 = ptr s 20 + 1 ∧
      ∀ reg : BitVec 5, reg ≠ 20 → ptr t reg = ptr s reg

def AntiDeadlockUpdateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running →
    s.pc = addr base 87 →
      Fetched (program base) s [(addr base 87, [], [])]
        ((s.writeReg64 (.gpr 21) (ptr s 9)).setPC (addr base 88))

end Quic.SetLossTimer.ARM64
