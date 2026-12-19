import Expected.QuicConnFindContract
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.ConnFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Region Equal)
open Registered

abbrev r : BitVec 5 → regidx := .Regidx

def expanded (x : BitVec 3) : regidx := r (8 + x.zeroExtend 5)

def executeSite : instruction → SailM ExecutionResult
  | .LOAD (off, src, dst, unsigned, width) => execute_LOAD off src dst unsigned width
  | .STORE (off, src, dst, width) => execute_STORE off src dst width
  | .RTYPE (src, first, dst, op) => execute_RTYPE src first dst op
  | .BTYPE (imm, src, first, op) => execute_BTYPE imm src first op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | .C_LD (0, .Cregidx src, .Cregidx dst) => execute_LOAD 0 (expanded src) (expanded dst) false 8
  | .C_LI (imm, dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_SLLI (imm, dst) => execute_SHIFTIOP imm dst dst .SLLI
  | .C_OR (.Cregidx dst, .Cregidx src) => execute_RTYPE (expanded src) (expanded dst) (expanded dst) .OR
  | .C_ADD (dst, src) => execute_RTYPE src dst dst .ADD
  | .C_BEQZ (imm, .Cregidx src) =>
    execute_BTYPE ((imm ++ 0#1).signExtend 13) (r 0) (expanded src) .BEQ
  | .C_J imm => execute_JAL (sign_extend (imm +++ 0#1)) (r 0)
  | .C_JR src => execute_JALR 0 src (r 0)
  | _ => pure (.Illegal_Instruction ())

def fetchOpcode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def observeAddress (s : RAMMachine) (src : regidx) (offset : Word)
    (width : Nat) : Option (Word × Nat) :=
  match (rX_bits src).run s with
  | .ok base _ => some (base + offset, width)
  | _ => none

def observe (s : RAMMachine) (pc : Word) (i : instruction) : Registered.TraceEvent :=
  (pc,
    match i with
    | .LOAD (off, src, _, _, width) => observeAddress s src (off.signExtend 64) width
    | .C_LD (0, .Cregidx src, _) => observeAddress s (r (8 + src.zeroExtend 5)) 0 8
    | _ => none,
    match i with
    | .STORE (off, _, dst, width) => observeAddress s dst (off.signExtend 64) width
    | _ => none)

inductive Fetched (target : Word) : RAMMachine → List Registered.TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) (pc : s.regs.get? .PC = some target) : Fetched target s [] s
  | next {s t u : RAMMachine} {pc : Word} {width : Nat} {i : instruction} {events : List Registered.TraceEvent}
      (atPC : s.regs.get? .PC = some pc) (notReturn : pc ≠ target)
      (fetch : fetchOpcode.run s = .ok (some (width, i)) s)
      (retired : (retireDecoded executeSite width i).run s = .ok true t)
      (tail : Fetched target t events u) : Fetched target s (observe s pc i :: events) u

def fetchImage : List UInt8 := image .linuxRV ++ [0x01, 0x00]
def half (offset : Nat) : BitVec 16 :=
  fetchImage[offset + 1]!.toBitVec ++ fetchImage[offset]!.toBitVec

structure CallState where
  start : RAMMachine
  pc : Word
  cid : Word
  length : Word
  node : Word
  output : Word
  physical : Word
  target : Word
  stack : Word

def input (p : CallState) (mapping : LinuxMapping) : Inputs :=
  let length := mappedBytes mapping p.length 8
  let count := mappedBytes mapping (p.node + 920) 8
  let table := mappedBytes mapping (p.node + 912) 8
  ⟨length, if length = 8 then mappedBytes mapping p.cid 8 else 0, table, count, fun index =>
    if index < count.toNat then
      let slot := p.node + BitVec.ofNat 64 (ConnAt.slotOffset table.toNat index)
      ⟨mappedBytes mapping (slot + 4) 4, cidBytes (mappedBytes mapping (slot + 96) 8),
        mappedBytes mapping (slot + 8) 8⟩
    else ⟨0, cidBytes 0, 0⟩⟩

def size (p : CallState) (mapping : LinuxMapping) : Nat :=
  (mappedBytes mapping p.node 8).toNat

def key (p : CallState) (mapping : LinuxMapping) : Registered.Public :=
  publicView p.pc p.cid p.length p.node p.output p.stack p.target (size p mapping) (input p mapping)

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine)
    (accessScope : Word → Nat → MemoryAccessType mem_payload → Prop) (addr : Word) (n : Nat) : Prop where
  inScope : accessScope addr n (.Load .Data)
  readable : ∀ i, i < n → mapping.readable (addr + BitVec.ofNat 64 i)
  granted : OrdinaryRead mapping s addr n (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s =
    .ok (.Virtaddr addr) s

structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  accessScope : Word → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.start mapping footprint accessScope
  wordPlatform : StableWordRAM p.start footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  physicalExtent : (Region.mk p.physical 8).Valid
  pc : p.start.regs.get? .PC = some p.pc
  cidReg : p.start.regs.get? .x10 = some p.cid
  lengthReg : p.start.regs.get? .x11 = some p.length
  nodeReg : p.start.regs.get? .x12 = some p.node
  outputReg : p.start.regs.get? .x13 = some p.output
  linkReg : p.start.regs.get? .x1 = some p.target
  stackReg : p.start.regs.get? .x2 = some p.stack
  stackAligned : p.stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  returnSeparate : ∀ i, i < 142 → p.target ≠ p.pc + BitVec.ofNat 64 i
  misa : p.start.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.start.regs.get? .senvcfg = some 0#64
  machine : p.start.regs.get? .menvcfg = some 0#64
  privilege : p.start.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Word, p.start.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run p.start = .ok m p.start
  tablePosition : (input p mapping).table.toNat = ConnAt.tableOffset
  codeExecutable : ∀ i, i < 144 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  codeScope : ∀ i n, (i, n) ∈ sites .linuxRV →
    let addr := p.pc + BitVec.ofNat 64 i
    accessScope addr 4 (.InstructionFetch ()) ∧ accessScope addr 2 (.InstructionFetch ()) ∧
      accessScope (addr + 2) 2 (.InstructionFetch ())
  code : ∀ i n, (i, n) ∈ sites .linuxRV → InitialFetchGranules mapping p.start
    (p.pc + BitVec.ofNat 64 i) (half i) (half (i + 2))
  lengthLoad : ReadGrant mapping p.start accessScope p.length 8
  cidLoad : (input p mapping).length = 8 → ∀ i, i < 8 →
    ReadGrant mapping p.start accessScope (p.cid + BitVec.ofNat 64 i) 1
  nodeLoad : ∀ i n, (n = 4 ∨ n = 8) → i % n = 0 → i + n ≤ size p mapping →
    ReadGrant mapping p.start accessScope (p.node + BitVec.ofNat 64 i) n
  output : OrdinaryWordWrite p.start p.output p.physical

structure State where
  context : Context
  machine : RAMMachine

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.start
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  layout : Layout .linuxRV (key s.context.p s.context.mapping)
  link : s.context.p.target = load.actualCall + 4
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
    (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
    s.context.p.output

def registered : Machine .linuxRV where
  State := State
  Memory := _
  admitted := Entry
  publicKey := fun _ s => key s.context.p s.context.mapping
  fetched := fun _ s es t => t.context = s.context ∧ Fetched s.context.p.target s.machine es t.machine
  input := fun s => input s.context.p s.context.mapping
  memory := fun s => s.machine.mem
  writeOutput := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputBytes := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.context.p.physical + BitVec.ofNat 64 i).toNat) →
    t.machine.mem[a]? = s.machine.mem[a]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
      reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.ConnFind.RISCV64
