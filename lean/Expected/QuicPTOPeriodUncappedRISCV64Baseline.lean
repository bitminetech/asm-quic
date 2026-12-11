import Expected.QuicPTOPeriodUncappedBaseline
import Expected.QuicPTOPeriodUncappedRISCV64Equal

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64

open Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure BaselineState where
  context : FullContext
  out : OutputRAM context
  machine : RAMMachine

def model : Target .linuxRV where
  State := BaselineState
  Memory := RAMMachine → Prop
  image := bytes
  publicView := fun s => ⟨s.context.p.base, s.context.p.target,
    ⟨s.context.p.conn, s.context.p.spacePtr, s.context.p.outPtr⟩,
    inputs s.context.toContext, none⟩
  entry := fun load s => s.machine = s.context.p.entry ∧ s.context.p.base = load.base ∧
    s.context.p.target = load.returnPC ∧
    LoadedCall load (fun a => mappedBytes s.context.map a 1) s.context.p.outPtr ∧
    mappedBytes s.context.map (s.context.p.base + 100) 2 = 0x0013#16 ∧
    apart s.context.p.base (bytes.length + 2) s.context.p.outPtr 8 ∧
    s.context.p.base.toNat + bytes.length + 2 ≤ 2^64
  trace := fun s => fullTrace s.context
  fetched := fun s trace t => FetchedFull s.context.p.base s.machine trace t.machine
  memory := fun s m => s.machine.mem = m.mem
  referenceMemory := fun s m => storeReference s.context s.out = m.mem
  status := fun t => (t.machine.regs.get? .x10).getD 0
  returned := fun s t => FullReturn s.context t.machine
  pc := fun t => (t.machine.regs.get? .PC).getD 0

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements .linuxRV model)

end Quic.PTOPeriodUncapped.RISCV64
