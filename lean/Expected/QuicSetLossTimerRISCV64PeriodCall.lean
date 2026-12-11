import Expected.QuicSetLossTimerRISCV64CallEdge
import Expected.QuicPTOPeriodRISCV64Equal

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def afterCall (base : Word) (s : RAMMachine) (i : Fin 4) : RAMMachine :=
  let pc := base + BitVec.ofNat 64 (callOffset i)
  let target := base + calleeOffset i
  put (put (put (put s .nextPC (pc + 4)) .nextPC target) .x1 (pc + 4)) .PC target

def PeriodCallExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (i : Fin 4)
    (callee : Quic.PTOPeriod.RISCV64.FullContext) (out : Quic.PTOPeriod.RISCV64.OutputRAM callee),
    let off := callOffset i
    let pc := base + BitVec.ofNat 64 off
    let continuation := pc + 4
    let target := base + calleeOffset i
    let stage := put s .nextPC continuation
    2 ≤ i.val →
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2)) →
    callee.p.base = target →
    callee.p.target = continuation →
    callee.p.entry = afterCall base s i →
    ∃ t, Fetched base s [(pc, none, none)] callee.p.entry ∧
      Quic.PTOPeriod.RISCV64.FetchedFull target callee.p.entry
        (Quic.PTOPeriod.RISCV64.fullTrace callee) t ∧
      t.mem = Quic.PTOPeriod.RISCV64.storeReference callee out ∧
      Quic.PTOPeriod.RISCV64.FullReturn callee t ∧ t.regs.get? .PC = some continuation ∧
      (Quic.PTOPeriod.RISCV64.fullTrace callee).length ≤ 30

end Quic.SetLossTimer.RISCV64
