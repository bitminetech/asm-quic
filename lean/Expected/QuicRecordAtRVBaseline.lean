import Expected.QuicRecordAtContract
import Requirements.QuicRecordAtRISCV64Equal

noncomputable section
namespace Quic.RecordAt.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

/-- At the word-aligned leaf the terminal c.jr fetch includes the first
halfword of the following linked nop. -/
def decodedFetchSites : List (Nat × Nat) :=
  offsets.flatMap fun off =>
    if off % 4 = 0 then [(off, 4)]
    else if (imageHalf off).toNat % 4 = 3 then [(off, 2), (off + 2, 2)]
    else [(off, 2)]

structure State where
  context : Context
  machine : RAMMachine

def inputWords (s : State) : Input :=
  let c := s.context
  ⟨mappedBytes c.mapping (c.p.input + 0x890) 8, mappedBytes c.mapping (c.p.input + 0x898) 8,
    mappedBytes c.mapping (c.p.input + 0x8a0) 8, mappedBytes c.mapping c.p.indexPtr 8⟩

structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  position : Position (inputWords s)
  link : s.context.p.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  executableCall : ∀ i, i < 6 → s.context.mapping.executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.context.p.output 8).Disjoint ⟨load.actualCall, 6⟩
  fetchedExtent : (Baseline.Region.mk s.context.p.pc 44).Valid
  protectedFetch : (Baseline.Region.mk s.context.p.output 8).Disjoint ⟨s.context.p.pc, 44⟩
  executablePadding : s.context.mapping.executable (s.context.p.pc + 42) ∧
    s.context.mapping.executable (s.context.p.pc + 43)
  terminalPadding : mappedBytes s.context.mapping (s.context.p.pc + 42) 2 = 0x0013

def events (s : State) : List Registered.TraceEvent :=
  let pcs := observedPCs s.context.p
  let addresses := observedAddresses s.context.p
  (List.range 15).map fun i =>
    ((pcs[i]!).getD 0,
      (if i = 1 then addresses[0]!
       else if i = 2 then addresses[1]!
       else if i = 4 then addresses[2]!
       else if i = 10 then addresses[3]!
       else none).map (·, 8),
      if i = 12 then (addresses[4]!).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := bytes
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.input, s.context.p.indexPtr,
    s.context.p.output, s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 15).run s.machine = .ok true t.machine ∧ es = events s ∧ decodedFetchSites = fetchSites .linuxRV
  input := inputWords
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x13 →
      reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.RecordAt.RISCV64
