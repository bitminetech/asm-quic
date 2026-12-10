import Expected.QuicMaskHeaderContract
import Requirements.QuicMaskHeaderRISCV64

noncomputable section

namespace Quic.MaskHeader.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

/-- Fetch granules at the registered word-aligned entry. -/
def decodedFetchSites : List (Nat × Nat) :=
  sites.flatMap fun off =>
    if off % 4 = 0 then [(off, 4)]
    else if (halfword off).toNat % 4 = 3 then [(off, 2), (off + 2, 2)]
    else [(off, 2)]

structure LoadedState where
  context : Context
  machine : RAMMachine

structure LoadedEntry (load : Load .linuxRV) (s : LoadedState) : Prop where
  core : Entry s.context
  initial : s.machine = s.context.initial
  atEntry : s.context.base = load.actualEntry
  entryAligned : s.context.base.toNat % 4 = 0
  link : s.context.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
  callExtentValid : (Baseline.Region.mk load.actualCall 6).Valid
  executableCall : ∀ i, i < 6 → s.context.mapping.executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.context.window 8).Disjoint ⟨load.actualCall, 6⟩

def registered : Machine .linuxRV where
  State := LoadedState
  Memory := _
  image := bytes
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.window, s.context.width,
    s.context.mask, s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s events t => t.context = s.context ∧
    (run sites.length).run s.machine = .ok (some events) t.machine ∧ decodedFetchSites = fetchSites .linuxRV
  input := fun s =>
    let c := s.context
    ⟨mappedBytes c.mapping c.window 8, mappedBytes c.mapping c.width 8, mappedBytes c.mapping c.mask 8⟩
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ r, ¬ modifiedRegister r → t.machine.regs.get? r = s.machine.regs.get? r

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.MaskHeader.RISCV64
