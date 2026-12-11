import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def callOffset (i : Fin 4) : Nat := [28, 80, 126, 206][i.val]'(by exact i.isLt)

def calleeOffset (i : Fin 4) : Word := if i.val < 2 then -4224 else -(BitVec.ofNat 64 Artifact.periodDistance)

def CallEdgeExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (i : Fin 4),
    let off := callOffset i
    let pc := base + BitVec.ofNat 64 off
    let continuation := pc + 4
    let target := base + calleeOffset i
    let stage := put s .nextPC continuation
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = put (put (put stage .nextPC target) .x1 continuation) .PC target

end Quic.SetLossTimer.RISCV64
