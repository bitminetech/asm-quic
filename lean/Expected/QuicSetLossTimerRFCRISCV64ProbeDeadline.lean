import Reference.QuicPTOPeriodUncapped
import Requirements.QuicSetLossTimerRFC9002
import Expected.QuicSetLossTimerRFCRISCV64Origin
import Expected.QuicSetLossTimerRFCRISCV64PeriodValue

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def PeriodValueGrants (mapping : LinuxMapping) (base sp status : Word)
    (s : RAMMachine) (fallback : Bool) (readStatus : Word) (mode : SATPMode) : Prop :=
  let off := statusBranchOffset fallback
  let branched := branchAt s base (off + 2) (off + 6) (decide (status ≠ 0))
  let read := registerAt branched base (off + 4) .x10 (mappedBytes mapping (sp + 56) 8)
  CompressedControlGrant mapping base s off (off + 6) ∧
  (status = 0 → ReadGrant mapping base branched (off + 2) (off + 4) (sp + 56) readStatus mode) ∧
  (status = 0 → CompressedControlGrant mapping base read (off + 4) (off + 8)) ∧
  (status ≠ 0 → SiteGrant mapping base branched (off + 6))

def OriginGrants (mapping : LinuxMapping) (base sp space clock : Word) (s : RAMMachine)
    (fallback : Bool) (clockStatus originStatus : Word) (clockMode originMode : SATPMode) : Prop :=
  (fallback = true → mappedBytes mapping (sp + 40) 8 = clock) ∧
  (fallback = true → ReadGrant mapping base s 302 304 (sp + 40) clockStatus clockMode) ∧
  ReadGrant mapping base (if fallback then registerAt s base 304 .x5 clock else s)
    (if fallback then 304 else 204) (deadlineAddSite fallback)
    (originAddress fallback space clock) originStatus originMode

def DeadlineGrants (mapping : LinuxMapping) (base origin period : Word)
    (s : RAMMachine) (fallback : Bool) : Prop :=
  let off := deadlineAddSite fallback
  let sum := origin + period
  let carry := sum.toNat < period.toNat
  let added := registerAt s base (off + 2) .x5 sum
  let tested := branchAt added base (off + 6) (off + 12) (decide carry)
  let sentinel := registerAt tested base (off + 8) .x6 unset
  let checked := branchAt sentinel base (off + 12) (off + 14) (decide (sum ≠ unset))
  SiteGrant mapping base s off ∧
  BranchGrant mapping base added (off + 2) (off + 12) ∧
  (¬carry → SiteGrant mapping base tested (off + 6)) ∧
  (¬carry → BranchGrant mapping base sentinel (off + 8) (off + 14)) ∧
  (carry → SiteGrant mapping base tested (off + 12)) ∧
  (¬carry → sum = unset → SiteGrant mapping base checked (off + 12))

def ProbeDeadlineExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn space clock origin : Word) (s : RAMMachine)
    (fallback : Bool) (r : Recovery) (kind : Space) (valueStatus clockStatus originStatus : Word)
    (valueMode clockMode originMode : SATPMode),
    let expected := Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff
    let period := expected.2.getD unset
    let valueTrace := periodValueTrace base sp expected.1 fallback
    let originEvents := originTrace base sp space clock fallback
    s.regs.get? .PC = some (atOffset base (statusBranchOffset fallback)) →
    s.regs.get? .x10 = some expected.1 →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn → s.regs.get? .x20 = some space →
    (expected.1 = 0 → mappedBytes mapping (sp + 56) 8 = period) →
    mappedBytes mapping (originAddress fallback space clock) 8 = origin →
    PeriodValueGrants mapping base sp expected.1 s fallback valueStatus valueMode →
    (∀ u, Fetched base s valueTrace u →
      OriginGrants mapping base sp space clock u fallback clockStatus originStatus clockMode originMode) →
    (∀ u, Fetched base s (valueTrace ++ originEvents) u →
      DeadlineGrants mapping base origin period u fallback) →
    ∃ t, Fetched base s ((valueTrace ++ originEvents) ++ deadlineAddTrace base origin period fallback) t ∧
      t.regs.get? .PC = some (atOffset base (deadlineAddSite fallback + 14)) ∧
      t.regs.get? .x5 = some (probeDeadline r kind origin) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = some space ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
