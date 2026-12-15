import Expected.QuicSetLossTimerRFCRISCV64LossGate
import Expected.QuicSetLossTimerRFCRISCV64Mask

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def probeGateTrace (base conn index flight : Word) : List Event :=
  [(atOffset base 160, none, none)] ++
    (if flight = 0 then [] else [(atOffset base 164, none, none), (atOffset base 166, none, none)] ++
      if index = 2 then [(atOffset base 170, some (conn + 72, 8), none),
        (atOffset base 174, none, none), (atOffset base 178, none, none)] else [])

structure MaskGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (off : Nat) : Prop where
  site : SiteGrant mapping base s off
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

def ProbeGateExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp conn index flight : Word) (s : RAMMachine)
    (flagsStatus : Word) (flagsMode : SATPMode),
    let flags := mappedBytes mapping (conn + 72) 8
    let rejected := flight = 0 ∨ (index = 2 ∧ flags &&& 8 = 0)
    let flightTest := branchAt s base 164 228 (decide (flight = 0))
    let appConst := registerAt flightTest base 166 .x6 2
    let appTest := branchAt appConst base 170 182 (decide (index ≠ 2))
    let flagRead := registerAt appTest base 174 .x5 flags
    let flagMask := registerAt flagRead base 178 .x5 (flags &&& 8)
    s.regs.get? .PC = some (atOffset base 160) →
    s.regs.get? .x5 = some flight → s.regs.get? .x18 = some index →
    s.regs.get? .x2 = some sp → s.regs.get? .x9 = some conn →
    BranchGrant mapping base s 160 228 →
    (flight ≠ 0 → SiteGrant mapping base flightTest 164) →
    (flight ≠ 0 → BranchGrant mapping base appConst 166 182) →
    (flight ≠ 0 → index = 2 → ReadGrant mapping base appTest 170 174 (conn + 72) flagsStatus flagsMode) →
    (flight ≠ 0 → index = 2 → MaskGrant mapping base flagRead 174) →
    (flight ≠ 0 → index = 2 → BranchGrant mapping base flagMask 178 228) →
    ∃ t, Fetched base s (probeGateTrace base conn index flight) t ∧
      t.regs.get? .PC = some (atOffset base (if rejected then 228 else 182)) ∧
      t.regs.get? .x2 = some sp ∧ t.regs.get? .x9 = some conn ∧ t.regs.get? .x18 = some index ∧
      t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
