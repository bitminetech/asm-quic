import Expected.QuicHandleContract
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Handle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region Equal)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev r : BitVec 5 → regidx := .Regidx

def executeSite : instruction → SailM ExecutionResult
  | .LOAD (off, src, dst, unsigned, width) => execute_LOAD off src dst unsigned width
  | .STORE (off, src, dst, width) => execute_STORE off src dst width
  | .RTYPE (src, first, dst, op) => execute_RTYPE src first dst op
  | .BTYPE (imm, src, first, op) => execute_BTYPE imm src first op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def offsets : List Nat := (List.range 20).map (4 * ·)

def imageHalf (offset : Nat) : BitVec 16 :=
  let bytes := image .linuxRV
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

structure CallState where
  entry : RAMMachine
  pc : Address
  statePtr : Address
  tablePtr : Address
  stridePtr : Address
  slotPtr : Address
  output : Address
  physical : Address
  table : Address
  stride : Address
  slot : Address
  generation : BitVec 32
  target : Address

def CallState.generationPtr (p : CallState) : Address := p.statePtr + p.slot

structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM mapping footprint scope
  wordPlatform : StableWordRAM footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  stateReg : p.entry.regs.get? .x10 = some p.statePtr
  tableReg : p.entry.regs.get? .x11 = some p.tablePtr
  strideReg : p.entry.regs.get? .x12 = some p.stridePtr
  slotReg : p.entry.regs.get? .x13 = some p.slotPtr
  outputReg : p.entry.regs.get? .x14 = some p.output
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
  tableExtent : (Region.mk p.tablePtr 8).Valid
  tableReadable : ∀ i, i < 8 → mapping.readable (p.tablePtr + BitVec.ofNat 64 i)
  outputApartTable : (Region.mk p.output 8).Disjoint ⟨p.tablePtr, 8⟩
  strideAligned : p.stridePtr.toNat % 8 = 0
  strideExtent : (Region.mk p.stridePtr 8).Valid
  strideReadable : ∀ i, i < 8 → mapping.readable (p.stridePtr + BitVec.ofNat 64 i)
  outputApartStride : (Region.mk p.output 8).Disjoint ⟨p.stridePtr, 8⟩
  slotAligned : p.slotPtr.toNat % 8 = 0
  slotExtent : (Region.mk p.slotPtr 8).Valid
  slotReadable : ∀ i, i < 8 → mapping.readable (p.slotPtr + BitVec.ofNat 64 i)
  outputApartSlot : (Region.mk p.output 8).Disjoint ⟨p.slotPtr, 8⟩
  generationAligned : p.generationPtr.toNat % 4 = 0
  generationExtent : (Region.mk p.generationPtr 4).Valid
  generationReadable : ∀ i, i < 4 → mapping.readable (p.generationPtr + BitVec.ofNat 64 i)
  outputApartGeneration : (Region.mk p.output 8).Disjoint ⟨p.generationPtr, 4⟩
  outputAligned : p.output.toNat % 8 = 0
  outputExtent : (Region.mk p.output 8).Valid
  codeExtent : (Region.mk p.pc 80).Valid
  codeExecutable : ∀ i, i < 80 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 80⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  tableScope : scope p.tablePtr 8 (.Load .Data)
  tableLoad : OrdinaryRead mapping p.entry p.tablePtr 8 (.Load .Data)
  tableUnmasked : (transform_effective_address (.Virtaddr p.tablePtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.tablePtr) p.entry
  table : p.table = mappedBytes mapping p.tablePtr 8
  strideScope : scope p.stridePtr 8 (.Load .Data)
  strideLoad : OrdinaryRead mapping p.entry p.stridePtr 8 (.Load .Data)
  strideUnmasked : (transform_effective_address (.Virtaddr p.stridePtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.stridePtr) p.entry
  stride : p.stride = mappedBytes mapping p.stridePtr 8
  slotScope : scope p.slotPtr 8 (.Load .Data)
  slotLoad : OrdinaryRead mapping p.entry p.slotPtr 8 (.Load .Data)
  slotUnmasked : (transform_effective_address (.Virtaddr p.slotPtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.slotPtr) p.entry
  slot : p.slot = mappedBytes mapping p.slotPtr 8
  generationScope : scope p.generationPtr 4 (.Load .Data)
  generationLoad : OrdinaryRead mapping p.entry p.generationPtr 4 (.Load .Data)
  generationUnmasked : (transform_effective_address (.Virtaddr p.generationPtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.generationPtr) p.entry
  generation : p.generation = mappedBytes mapping p.generationPtr 4
  output : OrdinaryWordWrite p.entry p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

def input (c : Context) : Input :=
  ⟨mappedBytes c.mapping c.p.tablePtr 8, mappedBytes c.mapping c.p.stridePtr 8,
    mappedBytes c.mapping c.p.slotPtr 8, mappedBytes c.mapping c.p.generationPtr 4⟩

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  layout : StateLayout (input s.context) s.context.p.statePtr s.context.p.tablePtr s.context.p.output
  link : s.context.p.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
    (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
    s.context.p.slotPtr s.context.p.stridePtr s.context.p.output s.context.stack
    ((input s.context).stride == 352)

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def steps (c : Context) : Nat := if (input c).stride == 352 then 17 else 18

def events (s : State) : List Registered.TraceEvent :=
  (List.range (steps s.context)).map fun i =>
    let machine := s.machine
    ( (observedReg i machine .PC).getD 0,
      if i = 0 then (observedReg i machine .x13).map (·, 8)
        else if i = 1 then (observedReg i machine .x11).map (·, 8)
        else if i = 4 then (observedReg i machine .x5).map (·, 4)
        else if i = 5 then (observedReg i machine .x12).map (·, 8)
        else none,
      if i = steps s.context - 3 then (observedReg i machine .x14).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun load s =>
    ⟨load.actualEntry, s.context.p.tablePtr, s.context.p.stridePtr, s.context.p.slotPtr,
      s.context.p.generationPtr, s.context.p.output, s.context.stack, load.actualCall + 4,
      (input s.context).stride == 352⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps (steps s.context)).run s.machine = .ok true t.machine ∧ es = events s
  input := fun s => input s.context
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x15 →
      t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.Handle.RISCV64
