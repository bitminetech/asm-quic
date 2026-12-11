import Expected.QuicSetLossTimerRISCV64Trace

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.Registered (result)

def publicLossIteration (base sp conn index previous candidate : Word) : List Event :=
  lookupSetupTrace base sp false ++ [(atOffset base 28, none, none)] ++
    lossIterationLeafTrace base sp ++
    [(atOffset base 32, some (sp + 56, 8), none), (atOffset base 34, none, none),
      (atOffset base 36, some (result index + conn + 56, 8), none)] ++
    lossSelectTrace base candidate previous

def publicLossScan (base sp conn : Word) (r : Recovery) : List Event :=
  let first := (r.space .initial).lossTime
  let second := (r.space .handshake).lossTime
  let third := (r.space .application).lossTime
  publicLossIteration base sp conn 0 unset first ++
    publicLossIteration base sp conn 1 first second ++
    publicLossIteration base sp conn 2 (earlier second first) third

def ptoSchedule (base sp conn : Word) (r : Recovery) (kind : Space) (trace : List Event) : Prop :=
  ∃ c : Quic.PTOPeriod.RISCV64.FullContext,
    c.p.base = base - BitVec.ofNat 64 Artifact.periodDistance ∧ c.p.conn = conn ∧
    c.p.spacePtr = sp + 48 ∧ c.p.outPtr = sp + 56 ∧
    Quic.PTOPeriod.RISCV64.inputs c.toContext = ⟨kind.id, r.smooth, r.variance, r.delay, r.backoff⟩ ∧
    trace = Quic.PTOPeriod.RISCV64.fullTrace c

def periodPrefix (base sp : Word) (fallback : Bool) : List Event :=
  periodSetupTrace base sp fallback ++ [(atOffset base (periodSetupStart fallback + 10), none, none)]

def periodSuffix (base sp conn clock : Word) (r : Recovery) (kind : Space) (fallback : Bool) : List Event :=
  let period := Quic.PTOPeriod.period kind.id r.smooth r.variance r.delay r.backoff
  (periodValueTrace base sp period.1 fallback ++ originTrace base sp (result kind.id + conn) clock fallback) ++
    deadlineAddTrace base (ptoOrigin fallback r kind) (period.2.getD unset) fallback

def periodSchedule (base sp conn clock : Word) (r : Recovery) (kind : Space) (fallback : Bool)
    (trace : List Event) : Prop :=
  ∃ leaf, ptoSchedule base sp conn r kind leaf ∧
    trace = (periodPrefix base sp fallback ++ leaf) ++ periodSuffix base sp conn clock r kind fallback

def probePrefix (base sp conn : Word) (r : Recovery) (kind : Space) : List Event :=
  ((lookupSetupTrace base sp true ++ [(atOffset base 80, none, none)]) ++ probeLookupTrace base sp) ++
    probeReadTrace base sp conn kind.id ++ probeGateTrace base conn kind.id (r.space kind).inFlight

def probeSchedule (base sp conn clock previous : Word) (r : Recovery) (kind : Space)
    (trace : List Event) : Prop :=
  if probeSkipped r kind then trace = probePrefix base sp conn r kind ++ probeAdvanceTrace base
  else ∃ period, periodSchedule base sp conn clock r kind false period ∧
    trace = ((probePrefix base sp conn r kind ++ period) ++
      probeUpdateTrace base (probeDeadline r kind (r.space kind).lastSent) previous) ++ probeAdvanceTrace base

def probeScanSchedule (base sp conn clock : Word) (r : Recovery) (trace : List Event) : Prop :=
  ∃ first second third,
    probeSchedule base sp conn clock unset r .initial first ∧
    probeSchedule base sp conn clock (flightDeadline r .initial) r .handshake second ∧
    probeSchedule base sp conn clock
      (earlier (flightDeadline r .handshake) (flightDeadline r .initial)) r .application third ∧
    trace = (first ++ second) ++ third

def antiSchedule (base sp conn clock previous : Word) (r : Recovery) (trace : List Event) : Prop :=
  let gate := antiGateTrace base conn previous r.role
  if needsFallback r previous then ∃ period, periodSchedule base sp conn clock r .initial true period ∧
    trace = (gate ++ period) ++ [(atOffset base 238, none, none)]
  else trace = gate

def DispatchSchedule (base sp conn clock : Word) (r : Recovery) (trace : List Event) : Prop :=
  let first := publicLossScan base sp conn r ++ lossGateTrace base conn (lossMinimum r) r.state
  if stopsAtLoss r then trace = first
  else ∃ scan anti, probeScanSchedule base sp conn clock r scan ∧
    antiSchedule base sp conn clock (probeMinimum r) r anti ∧ trace = (first ++ scan) ++ anti

def TimerSchedule (base sp conn clock : Word) (r : Recovery) (trace : List Event) : Prop :=
  ∃ body, DispatchSchedule base sp conn clock r body ∧
    trace = (entryTrace base sp ++ body) ++ finishTrace base conn sp

def TimerScheduledExpected : Prop :=
  ∀ (base stack conn clock : Word) (r : Recovery) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ExecutionAccess base stack conn clock r s →
    ∃ t trace, LinkedFetched base s trace t ∧ TimerSchedule base (stack - 64) conn clock r trace ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x10 = some (reference r).1

def TimerPublicTraceExpected : Prop :=
  ∀ base sp conn clock r a b, TimerSchedule base sp conn clock r a → TimerSchedule base sp conn clock r b → a = b

end Quic.SetLossTimer.RISCV64
