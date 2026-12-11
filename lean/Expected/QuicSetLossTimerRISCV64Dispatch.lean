import Expected.QuicSetLossTimerRISCV64LossScan
import Expected.QuicSetLossTimerRISCV64AntiDispatch

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def lossMinimum (r : Recovery) : Word :=
  earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)

abbrev stopsAtLoss (r : Recovery) : Prop := lossMinimum r ≠ unset ∨ 3 ≤ r.state.toNat

structure LossScanAccess (base sp conn : Word) (r : Recovery) (s : RAMMachine) where
  start : LossIterationEntry base sp conn 0 unset (r.space .initial).lossTime s
  second : ∀ u, LossIterationFetched base sp conn 0 unset (r.space .initial).lossTime s u start →
    Nonempty (LossIterationEntry base sp conn 1 (r.space .initial).lossTime (r.space .handshake).lossTime u)
  third : ∀ u v (next : LossIterationEntry base sp conn 1 (r.space .initial).lossTime (r.space .handshake).lossTime u),
    LossIterationFetched base sp conn 0 unset (r.space .initial).lossTime s u start →
    LossIterationFetched base sp conn 1 (r.space .initial).lossTime (r.space .handshake).lossTime u v next →
    Nonempty (LossIterationEntry base sp conn 2
      (earlier (r.space .handshake).lossTime (r.space .initial).lossTime) (r.space .application).lossTime v)

def LossScanFetched (base sp conn : Word) (r : Recovery) (s t : RAMMachine)
    (entry : LossScanAccess base sp conn r s) : Prop :=
  let first := (r.space .initial).lossTime
  let second := (r.space .handshake).lossTime
  let third := (r.space .application).lossTime
  ∃ u v, ∃ next : LossIterationEntry base sp conn 1 first second u,
    ∃ last : LossIterationEntry base sp conn 2 (earlier second first) third v,
    LossIterationFetched base sp conn 0 unset first s u entry.start ∧
    LossIterationFetched base sp conn 1 first second u v next ∧
    LossIterationFetched base sp conn 2 (earlier second first) third v t last

structure ProbeScanAccess (base sp conn clock : Word) (r : Recovery) (s : RAMMachine) where
  start : ProbeIterationEntry base sp conn clock unset s r .initial
  second : ∀ u, ProbeIterationFetched base sp conn clock unset s u r .initial start →
    Nonempty (ProbeIterationEntry base sp conn clock (flightDeadline r .initial) u r .handshake)
  third : ∀ u v (next : ProbeIterationEntry base sp conn clock (flightDeadline r .initial) u r .handshake),
    ProbeIterationFetched base sp conn clock unset s u r .initial start →
    ProbeIterationFetched base sp conn clock (flightDeadline r .initial) u v r .handshake next →
    Nonempty (ProbeIterationEntry base sp conn clock
      (earlier (flightDeadline r .handshake) (flightDeadline r .initial)) v r .application)

def ProbeScanFetched (base sp conn clock : Word) (r : Recovery) (s t : RAMMachine)
    (entry : ProbeScanAccess base sp conn clock r s) : Prop :=
  let first := flightDeadline r .initial
  let minimum := earlier (flightDeadline r .handshake) first
  ∃ u v, ∃ next : ProbeIterationEntry base sp conn clock first u r .handshake,
    ∃ last : ProbeIterationEntry base sp conn clock minimum v r .application,
    ProbeIterationFetched base sp conn clock unset s u r .initial entry.start ∧
    ProbeIterationFetched base sp conn clock first u v r .handshake next ∧
    ProbeIterationFetched base sp conn clock minimum v t r .application last

structure LossGateAccess (base conn : Word) (r : Recovery) (s : RAMMachine) where
  mapping : LinuxMapping
  status : Word
  mode : SATPMode
  stateVisible : mappedBytes mapping (conn + 8) 8 = r.state
  sentinel : SiteGrant mapping base s 54
  lossTest : BranchGrant mapping base (registerAt s base 56 .x5 unset) 56 240
  rest :
    let loss := lossMinimum r
    let state := mappedBytes mapping (conn + 8) 8
    let compared := registerAt s base 56 .x5 unset
    let ranLossGate := branchAt compared base 60 240 (decide (loss ≠ unset))
    let readState := registerAt ranLossGate base 64 .x5 state
    let limit := registerAt readState base 66 .x6 3
    let ranStateGate := branchAt limit base 70 240 (decide (3 ≤ state.toNat))
    (loss = unset → ReadGrant mapping base ranLossGate 60 64 (conn + 8) status mode) ∧
    (loss = unset → SiteGrant mapping base readState 64) ∧
    (loss = unset → BranchGrant mapping base limit 66 240) ∧
    (loss = unset → state.toNat < 3 → SiteGrant mapping base ranStateGate 70)

structure DispatchAccess (base sp conn clock : Word) (r : Recovery) (s : RAMMachine) where
  scan : LossScanAccess base sp conn r s
  gate : ∀ scanned, LossScanFetched base sp conn r s scanned scan → Nonempty (LossGateAccess base conn r scanned)
  probe : ∀ scanned gated, ¬stopsAtLoss r →
    LossScanFetched base sp conn r s scanned scan →
    Fetched base scanned (lossGateTrace base conn (lossMinimum r) r.state) gated →
    Nonempty (ProbeScanAccess base sp conn clock r gated)
  anti : ∀ gated scanned (entry : ProbeScanAccess base sp conn clock r gated),
    ProbeScanFetched base sp conn clock r gated scanned entry →
    Nonempty (AntiDispatchEntry base sp conn clock (probeMinimum r) scanned r)

def DispatchFetched (base sp conn clock : Word) (r : Recovery) (s t : RAMMachine)
    (entry : DispatchAccess base sp conn clock r s) : Prop :=
  ∃ scanned gated,
    LossScanFetched base sp conn r s scanned entry.scan ∧
    Fetched base scanned (lossGateTrace base conn (lossMinimum r) r.state) gated ∧
    gated.mem = scanned.mem ∧
    ((stopsAtLoss r ∧ t = gated) ∨
      (¬stopsAtLoss r ∧ ∃ probed, ∃ p : ProbeScanAccess base sp conn clock r gated,
        ProbeScanFetched base sp conn clock r gated probed p ∧
        AntiDispatchFetched base sp conn clock (probeMinimum r) probed t r)) ∧
    t.regs.get? .PC = some (atOffset base 240) ∧ t.regs.get? .x19 = some (choose r) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def DispatchExpected : Prop :=
  ∀ (base sp conn clock : Word) (r : Recovery) (s : RAMMachine),
    s.regs.get? .PC = some (atOffset base 20) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 0 → s.regs.get? .x19 = some unset →
    ∀ entry : DispatchAccess base sp conn clock r s,
    ∃ t, DispatchFetched base sp conn clock r s t entry

end Quic.SetLossTimer.RISCV64
