import Expected.QuicRefStreamContract
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RefStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region Equal)

set_option maxRecDepth 8192

abbrev r : BitVec 5 → regidx := .Regidx

private def expanded (reg : BitVec 3) : regidx := r (8 + reg.zeroExtend 5)

def executeSite : instruction → SailM ExecutionResult
  | .C_LD (0, .Cregidx src, .Cregidx dst) => execute_LOAD 0 (expanded src) (expanded dst) false 8
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .LOAD (off, src, dst, unsigned, width) => execute_LOAD off src dst unsigned width
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .STORE (off, src, base, width) => execute_STORE off src base width
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def offsets : List Nat := [0,2,4,8,12,16,20,24,28,30,34,38,42,46,50,54,56,60,62]

def imageHalf (offset : Nat) : BitVec 16 :=
  let bytes := image .linuxRV ++ rvFetchPadding
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def imageWord (offset : Nat) : BitVec 32 := imageHalf (offset + 2) ++ imageHalf offset

def steps : Path → Nat
  | .outOfTable => 9
  | .unused => 16
  | .stale => 19
  | .live => 18

structure CallState where
  entry : RAMMachine
  pc : Address
  state : Address
  stateSize : Nat
  refWord : Address
  output : Address
  physical : Address
  target : Address

def inputFrom (p : CallState) (map : LinuxMapping) : Input :=
  let refOffset := mappedBytes map p.refWord 8
  let ref := p.state + refOffset
  let table := mappedBytes map (p.state + 928) 8
  let count := mappedBytes map (p.state + 936) 8
  let index := mappedBytes map (ref + 4) 4
  let slot := p.state + selected table index
  ⟨refOffset, table, count, index, mappedBytes map (slot + 4) 4,
    mappedBytes map slot 2, mappedBytes map (ref + 2) 2⟩

/-- Read leases are given only for the addresses and branch paths the leaf uses. -/
def ReadLease (mapping : LinuxMapping) (s : RAMMachine)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (address : Address) (width : Nat) : Prop :=
  scope address width (.Load .Data) ∧ OrdinaryRead mapping s address width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s ∧
    address.toNat % width = 0

structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  stateReg : p.entry.regs.get? .x10 = some p.state
  refReg : p.entry.regs.get? .x11 = some p.refWord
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
  codeExtent : (Region.mk p.pc 66).Valid
  refExtent : (Region.mk p.refWord 8).Valid
  outputExtent : (Region.mk p.output 8).Valid
  outputAligned : p.output.toNat % 8 = 0
  outputRef : (Region.mk p.output 8).Disjoint ⟨p.refWord, 8⟩
  outputState : (Region.mk p.output 8).Disjoint ⟨p.state, p.stateSize⟩
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 66⟩
  codeAligned : ∀ i, i ∈ offsets →
    Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  refLoad : ReadLease mapping p.entry scope p.refWord 8
  countLoad : ReadLease mapping p.entry scope (p.state + 936) 8
  tableLoad : (inputFrom p mapping).index.toNat < (inputFrom p mapping).count.toNat →
    ReadLease mapping p.entry scope (p.state + 928) 8
  indexLoad : ReadLease mapping p.entry scope (p.state + (inputFrom p mapping).refOffset + 4) 4
  usedLoad : (inputFrom p mapping).index.toNat < (inputFrom p mapping).count.toNat →
    ReadLease mapping p.entry scope (p.state + (inputFrom p mapping).slotOffset + 4) 4
  genLoad : (inputFrom p mapping).index.toNat < (inputFrom p mapping).count.toNat →
    (inputFrom p mapping).used ≠ 0 →
    ReadLease mapping p.entry scope (p.state + (inputFrom p mapping).slotOffset) 2
  refGenLoad : (inputFrom p mapping).index.toNat < (inputFrom p mapping).count.toNat →
    (inputFrom p mapping).used ≠ 0 →
    ReadLease mapping p.entry scope (p.state + (inputFrom p mapping).refOffset + 2) 2
  output : OrdinaryWordWrite p.entry p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

def Context.input (c : Context) : Input := inputFrom c.p c.mapping

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  layout : ∃ layout : Layout s.context.p.state s.context.input.refOffset s.context.input.table s.context.input.count,
    layout.stateSize = s.context.p.stateSize
  link : s.context.p.target = load.actualCall + 4
  linked : Linked .linuxRV load s.context.mapping.byteAt

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def observation (base pc : Address) (s : RAMMachine) : TraceEvent :=
  let read := fun (r : Option Address) (off : Address) (width : Nat) => r.map fun (addr : Address) => (addr + off, width)
  let off := (pc - base).toNat
  (pc, match off with
    | 0 => read (s.regs.get? .x11) 0 8
    | 4 => read (s.regs.get? .x11) 4 4
    | 8 => read (s.regs.get? .x10) 936 8
    | 16 => read (s.regs.get? .x10) 928 8
    | 34 => read (s.regs.get? .x7) 4 4
    | 42 => read (s.regs.get? .x7) 0 2
    | 46 => read (s.regs.get? .x11) 2 2
    | _ => none,
    if off = 56 then read (s.regs.get? .x12) 0 8 else none)

def events (s : State) : List TraceEvent :=
  (List.range (steps s.context.input.path)).map fun i =>
    match (retireSteps i).run s.machine with
    | .ok true t => observation s.context.p.pc ((t.regs.get? .PC).getD 0) t
    | _ => (0, none, none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.state, s.context.p.refWord, s.context.p.output,
    s.context.stack, load.actualCall + 4, s.context.input.refOffset, s.context.input.slotOffset,
    s.context.input.path⟩
  stateSize := fun s => s.context.p.stateSize
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps (steps s.context.input.path)).run s.machine = .ok true t.machine ∧ es = events s
  input := fun s => s.context.input
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 →
      reg ≠ .x10 → reg ≠ .x11 → t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.RefStream.RISCV64
