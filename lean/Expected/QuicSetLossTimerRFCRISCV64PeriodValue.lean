import Expected.QuicSetLossTimerRFCRISCV64LossGate
import Expected.QuicSetLossTimerRFCRISCV64PeriodControl

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

structure CompressedControlGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine)
    (off target : Nat) : Prop where
  site : SiteGrant mapping base s off
  destination : Sail.BitVec.access (atOffset base target) 0 = 0#1
  stageCompressed : (currentlyEnabled .Ext_Zca).run (stageAt s base (off + 2)) =
    .ok true (stageAt s base (off + 2))

def periodValueTrace (base sp status : Word) (fallback : Bool) : List Event :=
  let off := statusBranchOffset fallback
  [(atOffset base off, none, none)] ++ if status = 0 then
    [(atOffset base (off + 2), some (sp + 56, 8), none), (atOffset base (off + 4), none, none)]
  else [(atOffset base (off + 6), none, none)]

def PeriodValueExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn status readStatus : Word) (s : RAMMachine)
    (fallback : Bool) (mode : SATPMode),
    let off := statusBranchOffset fallback
    let branched := branchAt s base (off + 2) (off + 6) (decide (status ≠ 0))
    let period := mappedBytes mapping (sp + 56) 8
    let read := registerAt branched base (off + 4) .x10 period
    s.regs.get? .PC = some (atOffset base off) →
    s.regs.get? .x10 = some status →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    CompressedControlGrant mapping base s off (off + 6) →
    (status = 0 → ReadGrant mapping base branched (off + 2) (off + 4) (sp + 56) readStatus mode) →
    (status = 0 → CompressedControlGrant mapping base read (off + 4) (off + 8)) →
    (status ≠ 0 → SiteGrant mapping base branched (off + 6)) →
    ∃ t, Fetched base s (periodValueTrace base sp status fallback) t ∧
      t.regs.get? .PC = some (atOffset base (off + 8)) ∧
      t.regs.get? .x10 = some (if status = 0 then period else unset) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
