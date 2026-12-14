import Expected.QuicSetLossTimerRFCRISCV64CreditSteps
import Expected.QuicSetLossTimerRFCRISCV64ProbeGate

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def creditPrefixTrace (base conn role : Word) : List Event :=
  [(atOffset base 70, some (conn + 16, 8), none), (atOffset base 74, none, none)] ++
  if role = 0 then [] else
    [(atOffset base 78, some (conn + 72, 8), none), (atOffset base 82, none, none),
      (atOffset base 86, none, none)]

def CreditPrefixExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn roleStatus flagsStatus : Word)
    (roleMode flagsMode : SATPMode) (s : RAMMachine),
    let role := mappedBytes mapping (conn + 16) 8
    let flags := mappedBytes mapping (conn + 72) 8
    let roleRead := registerAt s base 74 .x5 role
    let roleGate := branchAt roleRead base 78 136 (decide (role = 0))
    let flagsRead := registerAt roleGate base 82 .x5 flags
    let masked := registerAt flagsRead base 86 .x5 (flags &&& 32)
    let gate := branchAt masked base 90 136 (decide (flags &&& 32 ≠ 0))
    let t := if role = 0 then roleGate else gate
    s.regs.get? .PC = some (atOffset base 70) →
    s.regs.get? .x9 = some conn →
    ReadGrant mapping base s 70 74 (conn + 16) roleStatus roleMode →
    BranchGrant mapping base roleRead 74 136 →
    (role ≠ 0 → ReadGrant mapping base roleGate 78 82 (conn + 72) flagsStatus flagsMode) →
    (role ≠ 0 → MaskGrant mapping base flagsRead 82) →
    (role ≠ 0 → BranchGrant mapping base masked 86 136) →
    Fetched base s (creditPrefixTrace base conn role) t ∧
      t.regs.get? .PC = some (atOffset base (if role = 0 ∨ flags.getLsbD 5 then 136 else 90)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
