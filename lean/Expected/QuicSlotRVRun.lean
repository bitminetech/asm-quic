import Expected.QuicSlotRVFetch
import Expected.QuicSlotArithmetic
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract

structure Arguments where
  base : Word
  tablePtr : Word
  countPtr : Word
  stridePtr : Word
  handlePtr : Word
  state : Word
  output : Word
  physical : Word
  target : Word

def table (m : LinuxMapping) (a : Arguments) := mappedBytes m a.tablePtr 8
def count (m : LinuxMapping) (a : Arguments) := mappedBytes m a.countPtr 8
def stride (m : LinuxMapping) (a : Arguments) := mappedBytes m a.stridePtr 8
def handle (m : LinuxMapping) (a : Arguments) := mappedBytes m a.handlePtr 8
def candidateAddr (m : LinuxMapping) (a : Arguments) :=
  a.state + candidate (table m a) (stride m a) (handle m a)

def project (m : LinuxMapping) (a : Arguments) (off : Word) : Header :=
  ⟨mappedBytes m (a.state + off) 4, mappedBytes m (a.state + off + 4) 4⟩

def desired (m : LinuxMapping) (a : Arguments) :=
  result (table m a) (count m a) (stride m a) (handle m a) (project m a)

def InRange (m : LinuxMapping) (a : Arguments) : Prop := index (handle m a) < (count m a).toNat
def Current (m : LinuxMapping) (a : Arguments) : Prop :=
  mappedBytes m (candidateAddr m a) 4 = generation (handle m a)
def Vacant (m : LinuxMapping) (a : Arguments) : Prop :=
  mappedBytes m (candidateAddr m a + 4) 4 = 0

instance (m : LinuxMapping) (a : Arguments) : Decidable (InRange m a) := inferInstanceAs (Decidable (_ < _))
instance (m : LinuxMapping) (a : Arguments) : Decidable (Current m a) := inferInstanceAs (Decidable (_ = _))
instance (m : LinuxMapping) (a : Arguments) : Decidable (Vacant m a) := inferInstanceAs (Decidable (_ = _))

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine)
    (scope : Word → Nat → MemoryAccessType mem_payload → Prop) (a : Word) (size : Nat) : Prop where
  scope : scope a size (.Load .Data)
  ram : OrdinaryRead mapping s a size (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  aligned : a.toNat % size = 0

structure Context (m : LinuxMapping) (initial : RAMMachine) (a : Arguments)
    (footprint : Nat → Prop) (scope : Word → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  code : FetchContext m initial a.base footprint scope
  write : StableWordRAM initial footprint
  separate : ∀ i, i < 8 → ¬ footprint (a.physical + BitVec.ofNat 64 i).toNat
  linkReg : initial.regs.get? .x1 = some a.target
  targetAligned : Sail.BitVec.access a.target 0 = 0#1
  pc : initial.regs.get? .PC = some a.base
  tableReg : initial.regs.get? .x10 = some a.tablePtr
  countReg : initial.regs.get? .x11 = some a.countPtr
  strideReg : initial.regs.get? .x12 = some a.stridePtr
  handleReg : initial.regs.get? .x13 = some a.handlePtr
  stateReg : initial.regs.get? .x14 = some a.state
  outputReg : initial.regs.get? .x15 = some a.output
  table : ReadGrant m initial scope a.tablePtr 8
  count : ReadGrant m initial scope a.countPtr 8
  stride : ReadGrant m initial scope a.stridePtr 8
  handle : ReadGrant m initial scope a.handlePtr 8
  generation : InRange m a → ReadGrant m initial scope (candidateAddr m a) 4
  inUse : InRange m a → Current m a → ReadGrant m initial scope (candidateAddr m a + 4) 4
  outputAligned : a.output.toNat % 8 = 0
  outputLease : OrdinaryWordWrite initial a.output a.physical

def executionPath (m : LinuxMapping) (a : Arguments) : List Nat :=
  [0,2,6,10,14] ++
    (if InRange m a then
      [18,22,26,30,32,36,40,42] ++
        (if Current m a then [46,50] ++ (if Vacant m a then [54] else []) else [54])
    else [54]) ++ [56,60,62]

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

/-- Read the Sail program counter before every architectural retirement. -/
def retirePath (base : Word) : List Nat → SailM Bool
  | [] => pure true
  | off :: rest => do
      let pc ← get_arch_pc ()
      if pc = sitePC base off then
        let retired ← retireFetched executeSite
        if retired then retirePath base rest else pure false
      else pure false

def RunExpected : Prop := ∀ mapping initial a footprint scope,
  Context mapping initial a footprint scope →
  ∃ t, (retireSteps (executionPath mapping a).length).run initial = .ok true t ∧
    (retirePath a.base (executionPath mapping a)).run initial = .ok true t ∧
    t.mem = (patchWord initial a.physical (desired mapping a)).mem ∧
    t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some a.target ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x10 →
      reg ≠ .x13 → reg ≠ .x16 → reg ≠ .x17 → t.regs.get? reg = initial.regs.get? reg

end Quic.Slot.RISCV64
