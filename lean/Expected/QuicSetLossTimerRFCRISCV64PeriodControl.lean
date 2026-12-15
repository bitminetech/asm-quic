import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def statusBranchOffset (initial : Bool) : Nat := if initial then 294 else 196
def statusJumpOffset (initial : Bool) : Nat := if initial then 298 else 200

def PeriodBranchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base value : Word) (s : RAMMachine) (initial : Bool),
    let off := statusBranchOffset initial
    let pc := base + BitVec.ofNat 64 off
    let target := pc + 6
    let next := pc + 2
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x10 = some value →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = if value = 0 then put stage .PC next else put (put stage .nextPC target) .PC target

def PeriodJumpExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (initial : Bool),
    let off := statusJumpOffset initial
    let pc := base + BitVec.ofNat 64 off
    let target := pc + 4
    let stage := put s .nextPC (pc + 2)
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = put (put stage .nextPC target) .PC target

end Quic.SetLossTimer.RFC9002.RISCV64
