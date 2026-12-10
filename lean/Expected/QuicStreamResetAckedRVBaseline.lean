import Expected.QuicStreamResetAckedContract
import Requirements.QuicStreamResetAckedRISCV64Equal

noncomputable section
namespace Quic.StreamResetAcked.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

/-- At the word-aligned entry the final c.jr is only halfword aligned.
The preceding c.li fetch includes both compressed instruction halves. -/
def decodedFetchSites : List (Nat × Nat) :=
  offsets.flatMap fun offset =>
    if offset % 4 = 0 then [(offset, 4)]
    else if (imageHalf offset).toNat % 4 = 3 then [(offset, 2), (offset + 2, 2)]
    else [(offset, 2)]

structure State where
  context : Context
  machine : RAMMachine

structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  link : s.context.p.target = load.actualCall + 4
  callRegion : ∃ width, LinkedCall .linuxRV load width ∧
    (Baseline.Region.mk load.actualCall (4 + width)).Valid ∧
    (∀ i, i < 4 + width → s.context.mapping.executable (load.actualCall + BitVec.ofNat 64 i)) ∧
    (Baseline.Region.mk s.context.p.flags 8).Disjoint ⟨load.actualCall, 4 + width⟩

def events (s : State) : List Registered.TraceEvent :=
  let pcs := observedPCs s.context.p
  let addresses := observedAddresses s.context.p
  (List.range 5).map fun i =>
    ((pcs[i]!).getD 0,
      if i = 0 then (addresses[0]!).map (·, 8)
      else none,
      if i = 2 then (addresses[1]!).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := bytes
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.flags, s.context.p.flags, s.context.stack,
    load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 5).run s.machine = .ok true t.machine ∧ es = events s ∧ decodedFetchSites = fetchSites .linuxRV
  prior := fun s => mappedBytes s.context.mapping s.context.p.flags 8
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.StreamResetAcked.RISCV64
