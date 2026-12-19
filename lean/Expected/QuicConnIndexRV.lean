import Expected.QuicConnIndexContract
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.ConnIndex.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region Equal)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev r : BitVec 5 → regidx := .Regidx

private def expanded (reg : BitVec 3) : regidx := r (8 + reg.zeroExtend 5)

def executeSite : instruction → SailM ExecutionResult
  | .C_LD (0, .Cregidx src, .Cregidx dst) => execute_LOAD 0 (expanded src) (expanded dst) false 8
  | .C_SD (0, .Cregidx dst, .Cregidx src) => execute_STORE 0 (expanded src) (expanded dst) 8
  | .C_SRLI (imm, .Cregidx dst) => execute_SHIFTIOP imm (expanded dst) (expanded dst) .SRLI
  | .C_SUB (.Cregidx dst, .Cregidx src) => execute_RTYPE (expanded src) (expanded dst) (expanded dst) .SUB
  | .C_LUI (imm, dst) => execute_UTYPE ((imm.signExtend 20)) dst .LUI
  | .C_ADDI (imm, dst) => execute_ITYPE (imm.signExtend 12) dst dst .ADDI
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def offsets : List Nat := [0, 2, 4, 6, 8, 10, 14, 16, 18, 20]

def imageHalf (offset : Nat) : BitVec 16 :=
  let bytes := image .linuxRV ++ fetchPadding .linuxRV
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def decodedFetchSites : List (Nat × Nat) :=
  offsets.flatMap fun off =>
    if off % 4 = 0 then [(off, 4)]
    else if (imageHalf off).toNat % 4 = 3 then [(off, 2), (off + 2, 2)]
    else [(off, 2)]

structure CallState where
  entry : RAMMachine
  pc : Address
  tablePtr : Address
  indexPtr : Address
  output : Address
  physical : Address
  table : Address
  index : Address
  target : Address

/-- The initial physical footprint includes the page tables and all bytes
backing the mapped reads. The output lease is disjoint in physical storage. -/
structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  tableReg : p.entry.regs.get? .x10 = some p.tablePtr
  indexReg : p.entry.regs.get? .x11 = some p.indexPtr
  outputReg : p.entry.regs.get? .x12 = some p.output
  linkReg : p.entry.regs.get? .x1 = some p.target
  stack : Address
  stackReg : p.entry.regs.get? .x2 = some stack
  stackAligned : stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Address, p.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  tableAligned : p.tablePtr.toNat % 8 = 0
  inputAligned : p.indexPtr.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  tableExtent : (Region.mk p.tablePtr 8).Valid
  inputExtent : (Region.mk p.indexPtr 8).Valid
  outputExtent : (Region.mk p.output 8).Valid
  codeExtent : (Region.mk p.pc 24).Valid
  tableReadable : ∀ i, i < 8 → mapping.readable (p.tablePtr + BitVec.ofNat 64 i)
  inputReadable : ∀ i, i < 8 → mapping.readable (p.indexPtr + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 24 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputTable : (Region.mk p.output 8).Disjoint ⟨p.tablePtr, 8⟩
  outputInput : (Region.mk p.output 8).Disjoint ⟨p.indexPtr, 8⟩
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 24⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  tableScope : scope p.tablePtr 8 (.Load .Data)
  tableLoad : OrdinaryRead mapping p.entry p.tablePtr 8 (.Load .Data)
  tableUnmasked : (transform_effective_address (.Virtaddr p.tablePtr) (.Load .Data)).run p.entry = .ok (.Virtaddr p.tablePtr) p.entry
  table : p.table = mappedBytes mapping p.tablePtr 8
  loadScope : scope p.indexPtr 8 (.Load .Data)
  load : OrdinaryRead mapping p.entry p.indexPtr 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p.indexPtr) (.Load .Data)).run p.entry = .ok (.Virtaddr p.indexPtr) p.entry
  index : p.index = mappedBytes mapping p.indexPtr 8
  output : OrdinaryWordWrite p.entry p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  layout : ∃ layout : Layout s.context.p.table s.context.p.index,
    s.machine.regs.get? .x25 = some layout.connection.stateBase ∧
    s.context.p.tablePtr = layout.connection.stateBase + BitVec.ofNat 64 Quic.ConnAt.metadataOffset ∧
    (Region.mk s.context.p.output 8).Disjoint ⟨layout.connection.stateBase, layout.connection.stateSize⟩
  link : s.context.p.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
    (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
    s.context.p.indexPtr s.context.p.output s.context.stack

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def events (s : State) : List TraceEvent :=
  (List.range 10).map fun i =>
    let machine := s.machine
    ( (observedReg i machine .PC).getD 0,
      if i = 0 then (observedReg i machine .x11).map (·, 8)
        else if i = 1 then (observedReg i machine .x10).map (·, 8) else none,
      if i = 7 then (observedReg i machine .x12).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.tablePtr, s.context.p.indexPtr, s.context.p.output,
    s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 10).run s.machine = .ok true t.machine ∧ es = events s ∧ decodedFetchSites = fetchSites .linuxRV
  input := fun s => ⟨mappedBytes s.context.mapping s.context.p.tablePtr 8,
    mappedBytes s.context.mapping s.context.p.indexPtr 8⟩
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.ConnIndex.RISCV64
