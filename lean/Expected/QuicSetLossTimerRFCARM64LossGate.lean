import Expected.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event)
open Quic.PTOPeriod.ARM64 (addr ptr)

def lossGateAddress (s : State) : Word := ptr s 19 + 8

def lossGateTrace (base : Word) (s : State) : List Event :=
  [(addr base 21, [], []), (addr base 22, [], [])] ++
    if ptr s 21 ≠ unset then []
    else [(addr base 23, [(lossGateAddress s, 8)], []), (addr base 24, [], []),
          (addr base 25, [], [])]

def LossGateExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running → s.pc = addr base 21 →
    (ptr s 21 = unset → s.mem.canRead (lossGateAddress s) 8 = true) →
    let scan := ptr s 21 = unset ∧ (s.mem.read64 (lossGateAddress s)).toNat < 3
    ∃ t, Retired (program base) s (lossGateTrace base s) t ∧
      t.pc = addr base (if scan then 26 else 107) ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
