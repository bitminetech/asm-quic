import Expected.QuicSetLossTimerRFCRISCV64Amplification
import Expected.QuicSetLossTimerRFCRISCV64ProbeScanPointer
import Expected.QuicSetLossTimerRFCSelection
import Expected.QuicSetLossTimerRFCRISCV64LossScan
import Expected.QuicSetLossTimerRFCRISCV64AntiDispatch

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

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
  lossTest : BranchGrant mapping base (registerAt s base 56 .x5 unset) 56 324
  rest :
    let loss := lossMinimum r
    let state := mappedBytes mapping (conn + 8) 8
    let compared := registerAt s base 56 .x5 unset
    let ranLossGate := branchAt compared base 60 324 (decide (loss ≠ unset))
    let readState := registerAt ranLossGate base 64 .x5 state
    let limit := registerAt readState base 66 .x6 3
    (loss = unset → ReadGrant mapping base ranLossGate 60 64 (conn + 8) status mode) ∧
    (loss = unset → SiteGrant mapping base readState 64) ∧
    (loss = unset → BranchGrant mapping base limit 66 324)

structure DispatchAccess (base sp conn clock : Word) (i : Inputs) (s : RAMMachine) where
  scan : LossScanAccess base sp conn i.recovery s
  gate : ∀ scanned, LossScanFetched base sp conn i.recovery s scanned scan →
    Nonempty (LossGateAccess base conn i.recovery scanned)
  credit : ∀ scanned gated, ¬stopsAtLoss i.recovery →
    LossScanFetched base sp conn i.recovery s scanned scan →
    Fetched base scanned (lossGateTrace base conn (lossMinimum i.recovery) i.recovery.state) gated →
    Nonempty (CreditAccess base conn i gated)
  reset : ∀ loss gated checked,
    ¬stopsAtLoss i.recovery → ¬amplificationBlocked i →
    LossScanFetched base sp conn i.recovery s loss scan →
    Fetched base loss (lossGateTrace base conn (lossMinimum i.recovery) i.recovery.state) gated →
    Fetched base gated (creditTrace base conn i) checked →
    ∃ mapping, SiteGrant mapping base checked 136
  probe : ∀ loss gated checked initialized,
    ¬stopsAtLoss i.recovery → ¬amplificationBlocked i →
    LossScanFetched base sp conn i.recovery s loss scan →
    Fetched base loss (lossGateTrace base conn (lossMinimum i.recovery) i.recovery.state) gated →
    Fetched base gated (creditTrace base conn i) checked →
    Fetched base checked [(atOffset base 136, none, none)] initialized →
    Nonempty (ProbeScanAccess base sp conn clock i.recovery initialized)
  anti : ∀ loss gated checked initialized scanned (entry : ProbeScanAccess base sp conn clock i.recovery initialized),
    ¬stopsAtLoss i.recovery → ¬amplificationBlocked i →
    LossScanFetched base sp conn i.recovery s loss scan →
    Fetched base loss (lossGateTrace base conn (lossMinimum i.recovery) i.recovery.state) gated →
    Fetched base gated (creditTrace base conn i) checked →
    Fetched base checked [(atOffset base 136, none, none)] initialized →
    ProbeScanFetched base sp conn clock i.recovery initialized scanned entry →
    Nonempty (AntiDispatchEntry base sp conn clock
      (Quic.Space.Registered.result Space.application.id + conn) (probeMinimum i.recovery) scanned i)

def DispatchFetched (base sp conn clock : Word) (i : Inputs) (s t : RAMMachine)
    (entry : DispatchAccess base sp conn clock i s) : Prop :=
  let r := i.recovery
  ∃ scanned gated,
    LossScanFetched base sp conn r s scanned entry.scan ∧
    Fetched base scanned (lossGateTrace base conn (lossMinimum r) r.state) gated ∧
    gated.mem = scanned.mem ∧
    ((stopsAtLoss r ∧ t = gated) ∨
      (¬stopsAtLoss r ∧ ∃ checked,
        Fetched base gated (creditTrace base conn i) checked ∧ checked.mem = gated.mem ∧
        ((amplificationBlocked i ∧ t = checked) ∨
          (¬amplificationBlocked i ∧ ∃ initialized probed, ∃ p : ProbeScanAccess base sp conn clock r initialized,
            Fetched base checked [(atOffset base 136, none, none)] initialized ∧
            initialized.mem = checked.mem ∧
            ProbeScanFetched base sp conn clock r initialized probed p ∧
            AntiDispatchFetched base sp conn clock (Quic.Space.Registered.result Space.application.id + conn)
              (probeMinimum r) probed t i)))) ∧
    t.regs.get? .PC = some (atOffset base 324) ∧ t.regs.get? .x19 = some (choose i) ∧
    t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn

def DispatchExpected : Prop :=
  ∀ (base sp conn clock : Word) (i : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some (atOffset base 20) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    s.regs.get? .x18 = some 0 → s.regs.get? .x19 = some unset →
    ∀ entry : DispatchAccess base sp conn clock i s,
    ∃ t, DispatchFetched base sp conn clock i s t entry

end Quic.SetLossTimer.RFC9002.RISCV64
