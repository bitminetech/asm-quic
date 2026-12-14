import Expected.QuicSetLossTimerRFCRISCV64LookupRead
import Expected.QuicSetLossTimerRFCRISCV64Deadline

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def originSite (fallback : Bool) : Nat := if fallback then 302 else 204

def originAddress (fallback : Bool) (space clock : Word) : Word :=
  if fallback then clock else space + 64

def originTrace (base sp space clock : Word) (fallback : Bool) : List Event :=
  if fallback then [(atOffset base 302, some (sp + 40, 8), none), (atOffset base 304, some (clock, 8), none)]
  else [(atOffset base 204, some (space + 64, 8), none)]

def OriginExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp space clock period : Word) (s : RAMMachine)
    (fallback : Bool) (clockStatus originStatus : Word) (clockMode originMode : SATPMode),
    let address := originAddress fallback space clock
    let origin := mappedBytes mapping address 8
    let pointer := registerAt s base 304 .x5 clock
    let target := registerAt (if fallback then pointer else s) base (deadlineAddSite fallback) .x5 origin
    s.regs.get? .PC = some (atOffset base (originSite fallback)) →
    s.regs.get? .x2 = some sp → s.regs.get? .x20 = some space → s.regs.get? .x10 = some period →
    (fallback = true → mappedBytes mapping (sp + 40) 8 = clock) →
    (fallback = true → ReadGrant mapping base s 302 304 (sp + 40) clockStatus clockMode) →
    ReadGrant mapping base (if fallback then pointer else s) (if fallback then 304 else 204)
      (deadlineAddSite fallback) address originStatus originMode →
    Fetched base s (originTrace base sp space clock fallback) target ∧
      target.regs.get? .PC = some (atOffset base (deadlineAddSite fallback)) ∧
      target.regs.get? .x5 = some origin ∧ target.regs.get? .x10 = some period ∧
      target.regs.get? .x2 = some sp ∧ target.regs.get? .x9 = s.regs.get? .x9 ∧
      target.regs.get? .x18 = s.regs.get? .x18 ∧ target.regs.get? .x19 = s.regs.get? .x19 ∧
      target.regs.get? .x20 = some space ∧ target.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
