import Models.RISCV64Resident
import Expected.QuicRangesRemoveRISCV64Scalar
import Expected.QuicRangesRemoveRISCV64Write
import Expected.QuicRangesRemoveContract

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def mapping (physical : Address → Address) (s : RAMMachine) : LinuxMapping :=
  ⟨fun addr => (s.mem[(physical addr).toNat]?).getD 0, fun _ => True, fun _ => True⟩

def SpaceWord (cap : Nat) (space address : Address) : Prop :=
  ∃ (slot : Nat) (half : Address), slot < cap ∧ (half = 0 ∨ half = 8) ∧
      address = space + 8 + BitVec.ofNat 64 (16 * slot) + half

structure RunContext where
  initial : RAMMachine
  base : Address
  space : Address
  indexPtr : Address
  physical : Address → Address
  footprint : Nat → Prop

def RunContext.map (c : RunContext) (s : RAMMachine) : LinuxMapping := mapping c.physical s

def RunContext.addr (c : RunContext) (offset : Nat) : Address := c.base + BitVec.ofNat 64 offset

def capacity (c : RunContext) : Address := mappedBytes (c.map c.initial) (c.indexPtr+8) 8

structure Platform (c : RunContext) : Prop where
  capacitySupported : supportedCapacity (capacity c).toNat
  baseAligned : Sail.BitVec.access c.base 0 = 0#1
  spaceAligned : c.space.toNat % 8 = 0
  indexAligned : c.indexPtr.toNat % 8 = 0
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  status : ∃ value, c.initial.regs.get? .mstatus = some value ∧ _get_Mstatus_MPRV value = 0#1
  privilege : c.initial.regs.get? .cur_privilege = some .User
  translation : ∀ s, ResidentFrame c.footprint c.initial s →
    ∃ mode, (translationMode .User).run s = .ok mode s
  fetch : ∀ s offset, ResidentFrame c.footprint c.initial s → offset ∈ sites →
    InitialFetchGranules (c.map s) s (c.addr offset) (halfword offset) (halfword (offset + 2))
  read : ∀ s addr, ResidentFrame c.footprint c.initial s → ((addr = c.indexPtr ∨ addr = c.indexPtr+8) ∨ SpaceWord (capacity c).toNat c.space addr) →
    ((transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s) ∧
      OrdinaryRead (c.map s) s addr 8 (.Load .Data)
  readByte : ∀ s, ResidentFrame c.footprint c.initial s →
    ((transform_effective_address (.Virtaddr c.space) (.Load .Data)).run s = .ok (.Virtaddr c.space) s) ∧
      OrdinaryRead (c.map s) s c.space 1 (.Load .Data)
  writeByte : ∀ s, ResidentFrame c.footprint c.initial s → OrdinaryByteWrite s c.space (c.physical c.space)
  separatedByte : ¬ c.footprint (c.physical c.space).toNat
  write : ∀ s addr, ResidentFrame c.footprint c.initial s → SpaceWord (capacity c).toNat c.space addr →
    OrdinaryWordWrite s addr (c.physical addr)
  separated : ∀ addr, SpaceWord (capacity c).toNat c.space addr → ∀ k : Nat, k < 8 →
    ¬ c.footprint ((c.physical addr) + BitVec.ofNat 64 k).toNat

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n+1 => do
      let yes ← retire
      if yes then retireSteps n else pure false

def slotAddr (space : Address) (slot : Nat) : Address :=
  space + 8 + BitVec.ofNat 64 (16 * slot)

def wordAt (c : RunContext) (s : RAMMachine) (addr : Address) : Address := mappedBytes (c.map s) addr 8

def iterationSource (c : RunContext) (i : Nat) : Address := slotAddr c.space (i+1)

def copyState (c : RunContext) (s : RAMMachine) (i : Nat) : RAMMachine :=
  let src := iterationSource c i
  let dst := slotAddr c.space i
  let afterLow := patchWord s (c.physical dst) (wordAt c s src)
  patchWord afterLow (c.physical (dst+8)) (wordAt c afterLow (src+8))

structure LoopHead (c : RunContext) (p : ScalarInputs) (s : RAMMachine) (i n : Nat) : Prop where
  pc : s.regs.get? .PC = some (c.addr 20)
  live : ResidentFrame c.footprint c.initial s
  regs : ScalarRegisters p s
  linkAligned : Sail.BitVec.access p.link 0 = 0#1
  space : p.space = c.space
  cursor : p.cursor = BitVec.ofNat 64 i
  count : p.count = BitVec.ofNat 64 n
  first : p.first = c.space+8

def IterationExpected : Prop :=
  ∀ c s p i n, Platform c → LoopHead c p s i n → n ≤ (capacity c).toNat → i+1 < n →
    ∃ t q, (retireSteps 10).run s = .ok true t ∧ LoopHead c q t (i+1) n ∧
      q.link = p.link ∧ t.mem = (copyState c s i).mem

end Quic.RangesRemove.RISCV64
