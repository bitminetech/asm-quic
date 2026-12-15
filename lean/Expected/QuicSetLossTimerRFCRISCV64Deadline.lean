import Expected.QuicSetLossTimerRFCRISCV64LossGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def deadlineAddSite (fallback : Bool) : Nat := if fallback then 308 else 208

def deadlineAddTrace (base origin period : Word) (fallback : Bool) : List Event :=
  let off := deadlineAddSite fallback
  let sum := origin + period
  let carry := sum.toNat < period.toNat
  [(atOffset base off, none, none), (atOffset base (off + 2), none, none)] ++
    (if carry then [] else [(atOffset base (off + 6), none, none), (atOffset base (off + 8), none, none)]) ++
    (if carry ∨ sum = unset then [(atOffset base (off + 12), none, none)] else [])

def DeadlineExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base origin period : Word) (s : RAMMachine) (fallback : Bool),
    let off := deadlineAddSite fallback
    let sum := origin + period
    let carry := sum.toNat < period.toNat
    let added := registerAt s base (off + 2) .x5 sum
    let tested := branchAt added base (off + 6) (off + 12) (decide carry)
    let sentinel := registerAt tested base (off + 8) .x6 unset
    let checked := branchAt sentinel base (off + 12) (off + 14) (decide (sum ≠ unset))
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x5 = some origin → s.regs.get? .x10 = some period →
    SiteGrant mapping base s off →
    BranchGrant mapping base added (off + 2) (off + 12) →
    (¬carry → SiteGrant mapping base tested (off + 6)) →
    (¬carry → BranchGrant mapping base sentinel (off + 8) (off + 14)) →
    (carry → SiteGrant mapping base tested (off + 12)) →
    (¬carry → sum = unset → SiteGrant mapping base checked (off + 12)) →
    ∃ t, Fetched base s (deadlineAddTrace base origin period fallback) t ∧
      t.regs.get? .PC = some (atOffset base (off + 14)) ∧
      t.regs.get? .x5 = some (deadline origin period.toNat) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
