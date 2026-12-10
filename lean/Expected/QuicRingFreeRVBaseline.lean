import Expected.QuicRingFreeContract
import Requirements.QuicRingFreeRISCV64Equal

noncomputable section
namespace Quic.RingFree.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

def fetchImage : List UInt8 := bytes ++ [0x13, 0x00]

structure State where
  context : Context
  machine : RAMMachine

structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  link : s.context.p.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  continuationExecutable : ∀ i, i < 2 → s.context.mapping.executable
    (load.actualCall + 4 + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.context.p.output 8).Disjoint ⟨load.actualCall, 6⟩
  textExtent : (Baseline.Region.mk s.context.p.pc 24).Valid
  terminalPadding : highHalf s.context.mapping s.context.p.pc 20 = 0x0013
  protectedText : (Baseline.Region.mk s.context.p.output 8).Disjoint ⟨s.context.p.pc, 24⟩

def events (s : State) : List Registered.TraceEvent :=
  let pcs := observedPCs s.context.p
  let addresses := observedAddresses s.context.p
  (List.range 7).map fun i =>
    ((pcs[i]!).getD 0,
      if i = 1 then (addresses[0]!).map (·, 8)
      else if i = 2 then (addresses[1]!).map (·, 8)
      else none,
      if i = 4 then (addresses[2]!).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := fetchImage
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.input, s.context.p.output, s.context.stack,
    load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 7).run s.machine = .ok true t.machine ∧ es = events s
  count := fun s => mappedBytes s.context.mapping (s.context.p.input + 0x8a8) 8
  capacity := fun s => mappedBytes s.context.mapping (s.context.p.input + 0x898) 8
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.RingFree.RISCV64
