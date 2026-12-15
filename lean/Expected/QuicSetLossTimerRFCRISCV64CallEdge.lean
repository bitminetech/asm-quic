import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def callOffset (i : Fin 4) : Nat := [28, 146, 192, 290][i.val]'(by exact i.isLt)

def calleeOffset (i : Fin 4) : Word := if i.val < 2 then -5008 else Artifact.calleeOffset .linuxRV .pto

def afterCall (base : Word) (s : RAMMachine) (i : Fin 4) : RAMMachine :=
  let pc := base + BitVec.ofNat 64 (callOffset i)
  let target := base + calleeOffset i
  put (put (put (put s .nextPC (pc + 4)) .nextPC target) .x1 (pc + 4)) .PC target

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

end Quic.SetLossTimer.RFC9002.RISCV64
