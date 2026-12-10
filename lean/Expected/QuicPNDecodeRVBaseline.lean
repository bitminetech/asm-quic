import Expected.QuicPNDecodeContract
import Requirements.QuicPNDecodeRISCV64Fixed

noncomputable section

namespace Quic.PNDecode.RISCV64Fixed

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

/-- At the word-aligned entry, Sail's fetch of the terminal compressed return
includes the first halfword of the linked alignment nop. -/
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
  protectedCall : (Baseline.Region.mk s.context.output 8).Disjoint ⟨load.actualCall, 6⟩
  fetchedExtent : (Baseline.Region.mk s.context.base 184).Valid
  protectedFetch : (Baseline.Region.mk s.context.output 8).Disjoint ⟨s.context.base, 184⟩
  executablePadding : s.context.mapping.executable (s.context.base + 182) ∧
    s.context.mapping.executable (s.context.base + 183)
  paddingValue : s.context.upper = 0x0013

def registered : Machine .linuxRV where
  State := LoadedState
  Memory := _
  image := bytes
  admitted := LoadedEntry
  publicKey := fun load s => ⟨load.actualEntry, s.context.truncated, s.context.bits,
    s.context.largest, s.context.output, s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s events t => t.context = s.context ∧
    (run sites.length).run s.machine = .ok (some events) t.machine ∧ decodedFetchSites = fetchSites .linuxRV
  input := fun s =>
    let c := s.context
    ⟨mappedBytes c.mapping c.truncated 8, mappedBytes c.mapping c.bits 8, mappedBytes c.mapping c.largest 8⟩
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ r, ¬ modifiedRegister r → t.machine.regs.get? r = s.machine.regs.get? r

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.PNDecode.RISCV64Fixed
