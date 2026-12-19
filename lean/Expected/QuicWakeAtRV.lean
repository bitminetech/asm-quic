import Expected.QuicWakeAtContract
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.WakeAt.RISCV64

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
  | .BTYPE (imm, rhs, lhs, .BGEU) => execute_BTYPE imm rhs lhs .BGEU
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def retireSteps : Nat → SailM Bool
  | 0 => pure true
  | n + 1 => do
      let retired ← retireFetched executeSite
      if retired then retireSteps n else pure false

def offsets : List Nat := [0, 2, 4, 8, 10, 12]

def imageHalf (offset : Nat) : BitVec 16 :=
  rvFetchImage[offset + 1]!.toBitVec ++ rvFetchImage[offset]!.toBitVec

def decodedFetchSites (update : Bool) : List (Nat × Nat) :=
  (offsets.filter fun off => update || off != 8).flatMap fun off =>
    if off % 4 = 0 then [(off, 4)]
    else if (imageHalf off).toNat % 4 = 3 then [(off, 2), (off + 2, 2)]
    else [(off, 2)]

structure CallState where
  entry : RAMMachine
  pc : Address
  input : Address
  output : Address
  physical : Address
  time : Address
  wake : Address
  target : Address

/-- The mutable word is read only before the store. The transport
    premise for this load requires equality of the complete RAM image. -/
def wakeAccess (output : Address) (v : Address) (n : Nat)
    (op : MemoryAccessType mem_payload) : Prop :=
  v = output ∧ n = 8 ∧ op = .Load .Data

/-- The initial physical footprint includes the page tables and all bytes
backing the mapped reads. The output lease is disjoint in physical storage. -/
structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wakePlatform : StableOrdinaryRAM p.entry mapping (fun _ => True) (wakeAccess p.output)
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  inputReg : p.entry.regs.get? .x10 = some p.input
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
  inputAligned : p.input.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  inputExtent : (Region.mk p.input 8).Valid
  outputExtent : (Region.mk p.output 8).Valid
  codeExtent : (Region.mk p.pc 16).Valid
  inputReadable : ∀ i, i < 8 → mapping.readable (p.input + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 16 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputInput : (Region.mk p.output 8).Disjoint ⟨p.input, 8⟩
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 16⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  loadScope : scope p.input 8 (.Load .Data)
  load : OrdinaryRead mapping p.entry p.input 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p.input) (.Load .Data)).run p.entry = .ok (.Virtaddr p.input) p.entry
  time : p.time = mappedBytes mapping p.input 8
  wakeReadable : ∀ i, i < 8 → mapping.readable (p.output + BitVec.ofNat 64 i)
  wakeLoad : OrdinaryRead mapping p.entry p.output 8 (.Load .Data)
  wakeUnmasked : (transform_effective_address (.Virtaddr p.output) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.output) p.entry
  wake : p.wake = mappedBytes mapping p.output 8
  wakeBytes : ∀ i, i < 8 → p.entry.mem[(p.physical + BitVec.ofNat 64 i).toNat]? =
    some ((p.wake >>> (8 * i)).setWidth 8)
  output : OrdinaryWordWrite p.entry p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  link : s.context.p.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
    (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
    s.context.p.output

def observedReg (steps : Nat) (s : RAMMachine) (reg : Register) : Option (RegisterType reg) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? reg
  | _ => none

def updates (s : State) : Bool := s.context.p.time < s.context.p.wake

def events (s : State) : List TraceEvent :=
  (List.range (if updates s then 6 else 5)).map fun i =>
    let machine := s.machine
    ((observedReg i machine .PC).getD 0,
      if i = 0 then (observedReg i machine .x10).map (·, 8)
      else if i = 1 then (observedReg i machine .x11).map (·, 8) else none,
      if updates s ∧ i = 3 then (observedReg i machine .x11).map (·, 8) else none)

/-- The ordinary physical RAM view of the wake word, read little-endian. -/
def resultWord (s t : State) : Address :=
  mappedBytes ⟨fun address =>
    t.machine.mem[(s.context.p.physical + address).toNat]?.getD 0, fun _ => False, fun _ => False⟩ 0 8

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun load s => ⟨load.actualEntry, s.context.p.input, s.context.p.output,
    s.context.stack, load.actualCall + 4, s.context.p.time, s.context.p.wake⟩
  fetched := fun load s es t => t.context = s.context ∧
    (retireSteps (if updates s then 6 else 5)).run s.machine = .ok true t.machine ∧
    es = events s ∧ decodedFetchSites (updates s) = fetchSites .linuxRV
      ⟨load.actualEntry, s.context.p.input, s.context.p.output, s.context.stack,
       load.actualCall + 4, s.context.p.time, s.context.p.wake⟩
  time := fun s => s.context.p.time
  wake := fun s => s.context.p.wake
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  resultWord := resultWord
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x13 →
      t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.WakeAt.RISCV64
