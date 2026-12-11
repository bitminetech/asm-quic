import Expected.QuicSetLossTimerARM64CommitOrder
import Expected.QuicSetLossTimerARM64ProbeScanSchedule
import Expected.QuicSetLossTimerARM64AntiSchedule

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)

def publicLossGate (base conn minimum state : Word) : List Event :=
  [(addr base 21, [], []), (addr base 22, [], [])] ++
    if minimum ≠ unset then []
    else [(addr base 23, [(conn + stateOffset, 8)], []), (addr base 24, [], []),
          (addr base 25, [], [])] ++
      if state.toNat < 3 then [(addr base 26, [], [])] else []

def publicFlights (r : Recovery) : Word :=
  earlier (flightDeadline r .application)
    (earlier (flightDeadline r .handshake) (flightDeadline r .initial))

def publicProbePart (base sp conn clock : Word) (r : Recovery) : List Event :=
  publicProbeSpace base sp conn r.flags r .initial ++
    publicProbeSpace base sp conn r.flags r .handshake ++
    publicProbeSpace base sp conn r.flags r .application ++
    publicAntiFinish base sp conn clock (publicFlights r) r.role r.flags r

def beforeCommit (base : Word) (s : State) : List Event :=
  let conn := ptr s 0
  let clock := ptr s 1
  let r := recovery s.mem.read64 conn clock
  let minimum := earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)
  lossScanTrace base s ++ publicLossGate base conn minimum r.state ++
    if minimum = unset ∧ r.state.toNat < 3 then publicProbePart base (frame s) conn clock r else []

def TimerScheduleExpected : Prop :=
  ∀ base s, TimerExecutionEntry base s →
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ m t, LinkedFetched base s (beforeCommit base s ++ commitTail base s) t ∧ (beforeCommit base s).length ≤ 340 ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
      t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose r) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30

end Quic.SetLossTimer.ARM64
