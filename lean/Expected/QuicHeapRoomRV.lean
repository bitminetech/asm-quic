import Expected.QuicHeapRoomContract
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.HeapRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region Equal)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev r : BitVec 5 → regidx := .Regidx

private def expanded (reg : BitVec 3) : regidx := r (8 + reg.zeroExtend 5)

def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .C_SD (0, .Cregidx dst, .Cregidx src) => execute_STORE 0 (expanded src) (expanded dst) 8
  | .RTYPE (src, first, dst, op) => execute_RTYPE src first dst op
  | .C_ADDI (imm, dst) => execute_ITYPE (imm.signExtend 12) dst dst .ADDI
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def offsets : List Nat := [0, 4, 6, 10, 12, 14, 16]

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
  orderPtr : Address
  output : Address
  physical : Address
  order : BitVec 32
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
  orderReg : p.entry.regs.get? .x10 = some p.orderPtr
  outputReg : p.entry.regs.get? .x11 = some p.output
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
  inputAligned : p.orderPtr.toNat % 4 = 0
  outputAligned : p.output.toNat % 8 = 0
  inputExtent : (Region.mk p.orderPtr 4).Valid
  outputExtent : (Region.mk p.output 8).Valid
  codeExtent : (Region.mk p.pc 20).Valid
  inputReadable : ∀ i, i < 4 → mapping.readable (p.orderPtr + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 20 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputInput : (Region.mk p.output 8).Disjoint ⟨p.orderPtr, 4⟩
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 20⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  loadScope : scope p.orderPtr 4 (.Load .Data)
  load : OrdinaryRead mapping p.entry p.orderPtr 4 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p.orderPtr) (.Load .Data)).run p.entry = .ok (.Virtaddr p.orderPtr) p.entry
  order : p.order = mappedBytes mapping p.orderPtr 4
  output : OrdinaryWordWrite p.entry p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  orderValid : ValidOrder s.context.p.order
  link : s.context.p.target = load.actualCall + 4
  linked : ∃ caller : Caller, s.machine.regs.get? .x25 = some caller.stateBase ∧
    s.machine.regs.get? .x9 = some caller.connection ∧ LinkedCall .linuxRV load s.context.mapping.byteAt
      (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
      s.context.p.orderPtr s.context.p.output caller

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def events (s : State) : List TraceEvent :=
  (List.range 7).map fun i =>
    let machine := s.machine
    ( (observedReg i machine .PC).getD 0,
      if i = 0 then (observedReg i machine .x10).map (·, 4) else none,
      if i = 4 then (observedReg i machine .x11).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.orderPtr, s.context.p.output,
    s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 7).run s.machine = .ok true t.machine ∧ es = events s ∧ decodedFetchSites = fetchSites .linuxRV
  input := fun s => mappedBytes s.context.mapping s.context.p.orderPtr 4
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 →
      t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.HeapRoom.RISCV64
