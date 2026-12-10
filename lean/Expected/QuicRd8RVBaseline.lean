import Expected.QuicRd8Contract
import Requirements.QuicRd8RISCV64

noncomputable section
namespace Quic.Rd8.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

def fetchImage : List UInt8 := bytes ++ [0x13, 0x00]

structure State where
  context : Context
  machine : RAMMachine

structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.base = load.actualEntry
  entryAligned : s.context.p.base.toNat % 4 = 0
  link : s.context.p.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  textExtent : (Baseline.Region.mk s.context.p.base 24).Valid
  terminalPadding : highHalf s.context.map s.context.p.base 20 = 0x0013
  separateText : Apart s.context.p.output 8 s.context.p.base 24

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := fetchImage
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.input, s.context.p.count, s.context.p.output,
    s.context.p.stack, load.actualCall + 4, decide (sufficient (available s.context))⟩
  fetched := fun load s trace t => t.context = s.context ∧ Fetched load.actualEntry s.machine trace t.machine
  count := fun s => available s.context
  byte := fun s => mappedBytes s.context.map s.context.p.input 1
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.physical word).mem
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t =>
    NormalReturn s.context t.machine ∧ t.machine.regs.get? .PC = some (load.actualCall + 4)

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.Rd8.RISCV64
