import Expected.QuicSetLossTimerRFCRISCV64CallEdge
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

open Quic.Space.Registered Quic.Put24.Contract

def SpaceCallExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (i : Fin 4)
    (load : Load .linuxRV) (leaf : Quic.Space.RISCV64.State),
    let off := callOffset i
    let pc := base + BitVec.ofNat 64 off
    let continuation := pc + 4
    let target := base + calleeOffset i
    let stage := put s .nextPC continuation
    i.val < 2 →
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    load.actualEntry = target →
    load.actualCall = pc →
    leaf.machine = afterCall base s i →
    Quic.Space.RISCV64.Entry load leaf →
    ∃ t, Fetched base s [(pc, none, none)] leaf.machine ∧
      let model := Quic.Space.RISCV64.registered
      model.fetched load leaf (trace .linuxRV (model.publicKey load leaf)) t ∧
      model.Output leaf t ∧ model.returned load leaf t ∧ model.status t = some 0 ∧
      t.machine.regs.get? .PC = some continuation

end Quic.SetLossTimer.RFC9002.RISCV64
