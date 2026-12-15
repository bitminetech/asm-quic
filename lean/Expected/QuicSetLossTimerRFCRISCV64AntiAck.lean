import Expected.QuicSetLossTimerRFCRISCV64CreditSteps
import Expected.QuicSetLossTimerRFCRISCV64AckSentinel

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def antiAckTrace (base conn : Word) : List Event :=
  [(atOffset base 270, some (conn + 856, 8), none),
    (atOffset base 274, none, none), (atOffset base 276, none, none)]

def AntiAckExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base conn status : Word) (mode : SATPMode) (s : RAMMachine),
    let ack := mappedBytes mapping (conn + 856) 8
    let read := registerAt s base 274 .x5 ack
    let sentinel := registerAt read base 276 .x6 unset
    let t := branchAt sentinel base 280 324 (decide (ack ≠ unset))
    s.regs.get? .PC = some (atOffset base 270) →
    s.regs.get? .x9 = some conn →
    ReadGrant mapping base s 270 274 (conn + 856) status mode →
    SiteGrant mapping base read 274 →
    BranchGrant mapping base sentinel 276 324 →
    Fetched base s (antiAckTrace base conn) t ∧
      t.regs.get? .PC = some (atOffset base (if ack ≠ unset then 324 else 280)) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x9 = some conn ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
