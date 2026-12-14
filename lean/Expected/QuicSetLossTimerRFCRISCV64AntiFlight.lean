import Expected.QuicSetLossTimerRFCRISCV64CreditSteps

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def antiFlightTrace (base app previous : Word) : List Event :=
  [(atOffset base 236, none, none), (atOffset base 238, none, none)] ++
    if previous ≠ unset then [] else
      [(atOffset base 242, some (app + 488, 8), none), (atOffset base 246, none, none)]

def AntiFlightExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base app previous status : Word) (mode : SATPMode) (s : RAMMachine),
    let flight := mappedBytes mapping (app + 488) 8
    let sentinel := registerAt s base 238 .x5 unset
    let previousGate := branchAt sentinel base 242 324 (decide (previous ≠ unset))
    let read := registerAt previousGate base 246 .x5 flight
    let flightGate := branchAt read base 250 324 (decide (flight ≠ 0))
    let t := if previous ≠ unset then previousGate else flightGate
    s.regs.get? .PC = some (atOffset base 236) →
    s.regs.get? .x19 = some previous → s.regs.get? .x20 = some app →
    SiteGrant mapping base s 236 →
    BranchGrant mapping base sentinel 238 324 →
    (previous = unset → ReadGrant mapping base previousGate 242 246 (app + 488) status mode) →
    (previous = unset → BranchGrant mapping base read 246 324) →
    Fetched base s (antiFlightTrace base app previous) t ∧
      t.regs.get? .PC = some (atOffset base (if previous ≠ unset ∨ flight ≠ 0 then 324 else 250)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = some previous ∧
      t.regs.get? .x20 = some app ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
