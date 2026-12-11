import Expected.QuicSetLossTimerARM64

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def lossGateAddress (s : State) : Word := ptr s 19 + 8

def lossGateTrace (base : Word) (s : State) : List Event :=
  [(addr base 21, [], []), (addr base 22, [], [])] ++
    if ptr s 21 ≠ unset then []
    else [(addr base 23, [(lossGateAddress s, 8)], []), (addr base 24, [], []),
          (addr base 25, [], [])] ++
      if (s.mem.read64 (lossGateAddress s)).toNat < 3 then [(addr base 26, [], [])] else []

def LossGateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running → s.pc = addr base 21 →
    (ptr s 21 = unset → s.mem.canRead (lossGateAddress s) 8 = true) →
    let scan := ptr s 21 = unset ∧ (s.mem.read64 (lossGateAddress s)).toNat < 3
    ∃ t, Fetched (program base) s (lossGateTrace base s) t ∧
      t.pc = addr base (if scan then 27 else 88) ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ (scan → ptr t 20 = 0) ∧
      ∀ reg : BitVec 5, reg ≠ 9 → reg ≠ 20 → ptr t reg = ptr s reg

end Quic.SetLossTimer.ARM64
