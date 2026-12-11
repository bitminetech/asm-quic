import Expected.QuicSetLossTimerARM64Execution

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def commitTail (base : Word) (s : State) : List Event :=
  let stack := frame s
  [(addr base 88, [], [(ptr s 0 + lossTimerOffset, 8)]), (addr base 89, [], []),
   (addr base 90, [(stack + 32, 16)], []), (addr base 91, [(stack + 16, 16)], []),
   (addr base 92, [(stack, 16)], []), (addr base 93, [], [])]

def CommitOrderExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ before m t, LinkedFetched base s (before ++ commitTail base s) t ∧ before.length ≤ 340 ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
      t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose r) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

end Quic.SetLossTimer.ARM64
