import Expected.QuicSetLossTimerRISCV64LossGate
import Expected.QuicSetLossTimerRISCV64Mask

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def probeGateTrace (base conn index flight : Word) : List Event :=
  [(atOffset base 94, none, none)] ++
    (if flight = 0 then [] else [(atOffset base 98, none, none), (atOffset base 100, none, none)] ++
      if index = 2 then [(atOffset base 104, some (conn + 72, 8), none),
        (atOffset base 108, none, none), (atOffset base 112, none, none)] else [])

structure MaskGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (off : Nat) : Prop where
  site : SiteGrant mapping base s off
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

def ProbeGateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index flight : Word) (s : RAMMachine)
    (flagsStatus : Word) (flagsMode : SATPMode),
    let flags := mappedBytes mapping (conn + 72) 8
    let rejected := flight = 0 ∨ (index = 2 ∧ flags &&& 8 = 0)
    let flightTest := branchAt s base 98 162 (decide (flight = 0))
    let appConst := registerAt flightTest base 100 .x6 2
    let appTest := branchAt appConst base 104 116 (decide (index ≠ 2))
    let flagRead := registerAt appTest base 108 .x5 flags
    let flagMask := registerAt flagRead base 112 .x5 (flags &&& 8)
    s.regs.get? .PC = some (atOffset base 94) →
    s.regs.get? .x5 = some flight → s.regs.get? .x18 = some index →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    BranchGrant mapping base s 94 162 →
    (flight ≠ 0 → SiteGrant mapping base flightTest 98) →
    (flight ≠ 0 → BranchGrant mapping base appConst 100 116) →
    (flight ≠ 0 → index = 2 → ReadGrant mapping base appTest 104 108 (conn + 72) flagsStatus flagsMode) →
    (flight ≠ 0 → index = 2 → MaskGrant mapping base flagRead 108) →
    (flight ≠ 0 → index = 2 → BranchGrant mapping base flagMask 112 162) →
    ∃ t, Fetched base s (probeGateTrace base conn index flight) t ∧
      t.regs.get? .PC = some (atOffset base (if rejected then 162 else 116)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x18 = some index ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RISCV64
