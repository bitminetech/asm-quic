import Expected.QuicSetLossTimerRFCRISCV64Trace

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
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
  ∃ c : Quic.PTOPeriodUncapped.RISCV64.FullContext,
    c.p.base = (base + Artifact.calleeOffset .linuxRV .pto) ∧ c.p.conn = conn ∧
    c.p.spacePtr = sp + 48 ∧ c.p.outPtr = sp + 56 ∧
    Quic.PTOPeriodUncapped.RISCV64.inputs c.toContext = ⟨kind.id, r.smooth, r.variance, r.delay, r.backoff⟩ ∧
    trace = Quic.PTOPeriodUncapped.RISCV64.fullTrace c

def periodPrefix (base sp : Word) (fallback : Bool) : List Event :=
  periodSetupTrace base sp fallback ++ [(atOffset base (periodSetupStart fallback + 10), none, none)]

def periodSuffix (base sp conn clock : Word) (r : Recovery) (kind : Space) (fallback : Bool) : List Event :=
  let period := Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff
  (periodValueTrace base sp period.1 fallback ++ originTrace base sp (result kind.id + conn) clock fallback) ++
    deadlineAddTrace base (ptoOrigin fallback r kind) (period.2.getD unset) fallback

def periodSchedule (base sp conn clock : Word) (r : Recovery) (kind : Space) (fallback : Bool)
    (trace : List Event) : Prop :=
  ∃ leaf, ptoSchedule base sp conn r kind leaf ∧
    trace = (periodPrefix base sp fallback ++ leaf) ++ periodSuffix base sp conn clock r kind fallback

def probePrefix (base sp conn : Word) (r : Recovery) (kind : Space) : List Event :=
  ((lookupSetupTrace base sp true ++ [(atOffset base 146, none, none)]) ++ probeLookupTrace base sp) ++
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

def antiSchedule (base sp conn clock app previous : Word) (i : Inputs) (trace : List Event) : Prop :=
  let gate := antiGateTrace base conn app previous i
  if needsFallback i previous then ∃ period, periodSchedule base sp conn clock i.recovery .initial true period ∧
    trace = (gate ++ period) ++ [(atOffset base 322, none, none)]
  else trace = gate

def DispatchSchedule (base sp conn clock : Word) (i : Inputs) (trace : List Event) : Prop :=
  let r := i.recovery
  let first := publicLossScan base sp conn r ++ lossGateTrace base conn (lossMinimum r) r.state
  let credit := creditTrace base conn i
  let reset := [(atOffset base 136, none, none)]
  let app := Quic.Space.Registered.result Space.application.id + conn
  if stopsAtLoss r then trace = first
  else if amplificationBlocked i then trace = first ++ credit
  else ∃ scan anti, probeScanSchedule base sp conn clock r scan ∧
    antiSchedule base sp conn clock app (probeMinimum r) i anti ∧
    trace = (((first ++ credit) ++ reset) ++ scan) ++ anti

def TimerSchedule (base sp conn clock : Word) (i : Inputs) (trace : List Event) : Prop :=
  ∃ body, DispatchSchedule base sp conn clock i body ∧
    trace = (entryTrace base sp ++ body) ++ finishTrace base conn sp

def TimerScheduledExpected : Prop :=
  ∀ (base stack conn clock : Word) (i : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ExecutionAccess base stack conn clock i s →
    ∃ t trace, LinkedFetched base s trace t ∧ TimerSchedule base (stack - 64) conn clock i trace ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x10 = some (reference i).1

def TimerPublicTraceExpected : Prop :=
  ∀ base sp conn clock i a b, TimerSchedule base sp conn clock i a → TimerSchedule base sp conn clock i b → a = b

end Quic.SetLossTimer.RFC9002.RISCV64
