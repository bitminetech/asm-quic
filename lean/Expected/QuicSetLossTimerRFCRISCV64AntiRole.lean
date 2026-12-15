import Expected.QuicSetLossTimerRFCRISCV64ProbeGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def antiRoleTrace (base conn role : Word) : List Event :=
  [(atOffset base 250, some (conn + 16, 8), none), (atOffset base 254, none, none)] ++
    if role ≠ 0 then [] else
      [(atOffset base 258, some (conn + 72, 8), none), (atOffset base 262, none, none),
        (atOffset base 266, none, none)]

def AntiRoleExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn previous : Word) (s : RAMMachine)
    (roleStatus flagStatus : Word) (roleMode flagMode : SATPMode),
    let role := mappedBytes mapping (conn + 16) 8
    let flags := mappedBytes mapping (conn + 72) 8
    let denied := role ≠ 0 ∨ flags &&& 8 ≠ 0
    let roleRead := registerAt s base 254 .x5 role
    let afterRole := branchAt roleRead base 258 324 (decide (role ≠ 0))
    let flagRead := registerAt afterRole base 262 .x5 flags
    let flagMask := registerAt flagRead base 266 .x5 (flags &&& 8)
    s.regs.get? .PC = some (atOffset base 250) →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn → s.regs.get? .x19 = some previous →
    ReadGrant mapping base s 250 254 (conn + 16) roleStatus roleMode →
    BranchGrant mapping base roleRead 254 324 →
    (role = 0 → ReadGrant mapping base afterRole 258 262 (conn + 72) flagStatus flagMode) →
    (role = 0 → MaskGrant mapping base flagRead 262) →
    (role = 0 → BranchGrant mapping base flagMask 266 324) →
    ∃ t, Fetched base s (antiRoleTrace base conn role) t ∧
      t.regs.get? .PC = some (atOffset base (if denied then 324 else 270)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x19 = some previous ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
