import Expected.QuicSetLossTimerRISCV64ProbeGate

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def antiGateTrace (base conn previous role : Word) : List Event :=
  [(atOffset base 170, none, none), (atOffset base 172, none, none)] ++
    if previous ≠ unset then [] else
      [(atOffset base 176, some (conn + 16, 8), none), (atOffset base 180, none, none)] ++
      if role ≠ 0 then [] else
        [(atOffset base 184, some (conn + 72, 8), none), (atOffset base 188, none, none),
          (atOffset base 192, none, none)]

def AntiGateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn previous : Word) (s : RAMMachine)
    (roleStatus flagStatus : Word) (roleMode flagMode : SATPMode),
    let role := mappedBytes mapping (conn + 16) 8
    let flags := mappedBytes mapping (conn + 72) 8
    let denied := previous ≠ unset ∨ role ≠ 0 ∨ flags &&& 8 ≠ 0
    let sentinel := registerAt s base 172 .x5 unset
    let afterPrevious := branchAt sentinel base 176 240 (decide (previous ≠ unset))
    let roleRead := registerAt afterPrevious base 180 .x5 role
    let afterRole := branchAt roleRead base 184 240 (decide (role ≠ 0))
    let flagRead := registerAt afterRole base 188 .x5 flags
    let flagMask := registerAt flagRead base 192 .x5 (flags &&& 8)
    s.regs.get? .PC = some (atOffset base 170) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn → s.regs.get? .x19 = some previous →
    SiteGrant mapping base s 170 →
    BranchGrant mapping base sentinel 172 240 →
    (previous = unset → ReadGrant mapping base afterPrevious 176 180 (conn + 16) roleStatus roleMode) →
    (previous = unset → BranchGrant mapping base roleRead 180 240) →
    (previous = unset → role = 0 → ReadGrant mapping base afterRole 184 188 (conn + 72) flagStatus flagMode) →
    (previous = unset → role = 0 → MaskGrant mapping base flagRead 188) →
    (previous = unset → role = 0 → BranchGrant mapping base flagMask 192 240) →
    ∃ t, Fetched base s (antiGateTrace base conn previous role) t ∧
      t.regs.get? .PC = some (atOffset base (if denied then 240 else 196)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x19 = some previous ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RISCV64
