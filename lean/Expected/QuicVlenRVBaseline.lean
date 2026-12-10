import Expected.QuicVlenContract
import Requirements.QuicVlenRISCV64

noncomputable section
namespace Quic.Vlen.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

def fetchImage : List UInt8 := imageBytes.map (fun b => UInt8.ofNat b.toNat)

structure State where
  context : EntryContext
  machine : RAMMachine

/-- The linked entry is aligned to four bytes. The compressed return at
    offset 46 therefore uses a halfword-only fetch inside the symbol. -/
structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.initial
  core : Entry s.context
  atEntry : s.context.base = load.actualEntry
  entryAligned : s.context.base.toNat % 4 = 0
  link : s.context.target = load.actualCall + 4
  callExtent : (Baseline.Region.mk load.actualCall 6).Valid
  executableCall : ∀ i < 6, s.context.mapping.executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.context.output 8).Disjoint ⟨load.actualCall, 6⟩

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := fetchImage
  admitted := LoadedEntry
  publicKey := fun load s => ⟨⟨load.actualEntry, s.context.input, s.context.output, s.context.stack,
    load.actualCall + 4⟩, selectedWidth (value s.context)⟩
  fetched := fun _ s pcs t => t.context = s.context ∧
    (run (fuel s.context)).run s.machine = .ok (some pcs) t.machine
  value := fun s => value s.context
  bound := fun entry => entry.core.valueBound
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.physical + BitVec.ofNat 64 i).toNat]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
      t.machine.regs.get? r = s.machine.regs.get? r

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.Vlen.RISCV64
