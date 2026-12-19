import Expected.QuicLayoutContract
import Expected.QuicLayoutImages
import Models.RISCV64StableRAM
import Models.RISCV64WordRAM

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region Equal)

set_option maxRecDepth 8192

abbrev r : BitVec 5 → regidx := .Regidx

def executeScalar : instruction → SailM ExecutionResult
  | .LOAD (off, src, dst, unsigned, width) => execute_LOAD off src dst unsigned width
  | .STORE (off, src, dst, width) => execute_STORE off src dst width
  | .RTYPE (src, first, dst, op) => execute_RTYPE src first dst op
  | .BTYPE (imm, src, first, op) => execute_BTYPE imm src first op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .MUL (src, first, dst, operation) => execute_MUL src first dst operation
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def expand (i : instruction) : instruction :=
  let expanded := match i with
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_MV (dst, src) => execute_C_MV dst src
    | .C_SD (imm, dst, src) => execute_C_SD imm dst src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match expanded with
  | .ExecuteAs scalar => scalar
  | _ => i

def executeSite (i : instruction) : SailM ExecutionResult :=
  executeScalar (expand i)

def fetchInstruction : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def isReturn : instruction → Bool
  | .C_JR (.Regidx reg) => reg == 1
  | _ => false

def reg (s : RAMMachine) (src : regidx) : Address :=
  match (rX_bits src).run s with
  | .ok x _ => x
  | _ => 0

def observe (s : RAMMachine) (width : Nat) (i : instruction) : Observation :=
  let pc := (s.regs.get? .PC).getD 0
  let fetches := if pc.toNat % 4 = 0 then [⟨Access.fetch, pc, 4⟩]
    else [⟨Access.fetch, pc, 2⟩] ++
      (if width = 4 then [⟨Access.fetch, pc + 2, 2⟩] else [])
  ⟨pc, fetches,
    match expand i with
    | .LOAD (offset, base, _, _, bytes) =>
      [⟨.read, reg s base + offset.signExtend 64, bytes⟩]
    | _ => [],
    match expand i with
    | .STORE (offset, _, base, bytes) =>
      [⟨.write, reg s base + offset.signExtend 64, bytes⟩]
    | _ => []⟩

inductive Fetched : RAMMachine → List Observation → RAMMachine → Prop where
  | ret {s u t width i}
      (loaded : fetchInstruction.run s = .ok (some (width, i)) u)
      (returns : isReturn i = true)
      (retired : (retireDecoded executeSite width i).run u = .ok true t) :
      Fetched s [observe s width i] t
  | next {s u v t width i trace}
      (loaded : fetchInstruction.run s = .ok (some (width, i)) u)
      (continues : isReturn i = false)
      (retired : (retireDecoded executeSite width i).run u = .ok true v)
      (remaining : Fetched v trace t) :
      Fetched s (observe s width i :: trace) t

def offsets : List Nat :=
  [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 42, 46, 50, 52, 56, 58, 62, 66, 70, 72, 76,
   80, 84, 88, 92, 96, 98, 102, 104, 106, 110, 114, 118, 122, 126, 128, 130, 134, 138, 142,
   146, 150, 154, 156, 158, 162, 166, 170, 174, 178, 182, 186, 190, 194, 196, 200, 204,
   208, 212, 216, 218, 222, 224, 228, 230, 232, 236, 240, 244, 246, 250, 254, 256, 260,
   264, 268, 270, 274, 278, 280, 282, 284, 286, 288, 290, 292]

def imageHalf (offset : Nat) : BitVec 16 :=
  let bytes := fetchImage .linuxRV
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

structure Context where
  entry : RAMMachine
  pc : Address
  configPtr : Address
  extentPtr : Address
  outputPtr : Address
  physical : Address
  stack : Address
  continuation : Address
  mapping : LinuxMapping
  writable : Address → Prop
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop

def byteAt (c : Context) (base : Address) : Bytes :=
  fun i => UInt8.ofBitVec (c.mapping.byteAt (base + BitVec.ofNat 64 i))

def key (c : Context) : Registered.Public :=
  publicView c.pc c.configPtr c.extentPtr c.outputPtr c.stack c.continuation
    (byteAt c c.extentPtr) (byteAt c c.configPtr)

structure State where
  context : Context
  machine : RAMMachine

structure Entry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.entry
  atEntry : s.context.pc = load.actualEntry
  entryAligned : s.context.pc.toNat % 4 = 0
  pc : s.context.entry.regs.get? .PC = some s.context.pc
  configReg : s.context.entry.regs.get? .x10 = some s.context.configPtr
  extentReg : s.context.entry.regs.get? .x11 = some s.context.extentPtr
  outputReg : s.context.entry.regs.get? .x12 = some s.context.outputPtr
  linkReg : s.context.entry.regs.get? .x1 = some s.context.continuation
  stackReg : s.context.entry.regs.get? .x2 = some s.context.stack
  link : s.context.continuation = load.actualCall + 4
  targetAligned : Sail.BitVec.access s.context.continuation 0 = 0#1
  stackAligned : s.context.stack.toNat % 16 = 0
  configAligned : s.context.configPtr.toNat % 8 = 0
  extentAligned : s.context.extentPtr.toNat % 8 = 0
  outputAligned : s.context.outputPtr.toNat % 8 = 0
  configExtent : (Region.mk s.context.configPtr (key s.context).configExtent).Valid
  extentExtent : (Region.mk s.context.extentPtr 16).Valid
  outputExtent : (Region.mk s.context.outputPtr (key s.context).outputExtent).Valid
  physicalExtent : (Region.mk s.context.physical (min resultSize (key s.context).outputExtent)).Valid
  codeExtent : (Region.mk s.context.pc (fetchImage .linuxRV).length).Valid
  outputConfig : (Region.mk s.context.outputPtr (key s.context).outputExtent).Disjoint
    ⟨s.context.configPtr, (key s.context).configExtent⟩
  outputExtents : (Region.mk s.context.outputPtr (key s.context).outputExtent).Disjoint
    ⟨s.context.extentPtr, 16⟩
  outputCode : (Region.mk s.context.outputPtr (key s.context).outputExtent).Disjoint
    ⟨s.context.pc, (fetchImage .linuxRV).length⟩
  codeExecutable : ∀ i, i < (fetchImage .linuxRV).length →
    s.context.mapping.executable (s.context.pc + BitVec.ofNat 64 i)
  configReadable : ∀ i, i < (key s.context).configExtent →
    s.context.mapping.readable (s.context.configPtr + BitVec.ofNat 64 i)
  extentReadable : ∀ i, i < 16 → s.context.mapping.readable (s.context.extentPtr + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < (key s.context).outputExtent →
    s.context.writable (s.context.outputPtr + BitVec.ofNat 64 i)
  platform : StableOrdinaryRAM s.context.entry s.context.mapping s.context.footprint s.context.scope
  wordPlatform : StableWordRAM s.context.entry s.context.footprint
  separate : ∀ i, i < min resultSize (key s.context).outputExtent →
    ¬ s.context.footprint (s.context.physical + BitVec.ofNat 64 i).toNat
  misa : s.context.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.context.entry.regs.get? .senvcfg = some 0#64
  machine : s.context.entry.regs.get? .menvcfg = some 0#64
  privilege : s.context.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Address,
    s.context.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run s.context.entry = .ok m s.context.entry
  codeAligned : ∀ i, i ∈ offsets →
    Sail.BitVec.access (s.context.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    s.context.scope (s.context.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    s.context.scope (s.context.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    s.context.scope ((s.context.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules s.context.mapping s.context.entry
    (s.context.pc + BitVec.ofNat 64 i) (imageHalf i) (imageHalf (i+2))
  configWord : ∀ i ∈ configOffsets, i + 8 ≤ (key s.context).configExtent →
    let address := s.context.configPtr + BitVec.ofNat 64 i
    s.context.scope address 8 (.Load .Data) ∧
    OrdinaryRead s.context.mapping s.context.entry address 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s.context.entry =
      .ok (.Virtaddr address) s.context.entry
  extentWord : ∀ i, i = 0 ∨ i = 8 →
    let address := s.context.extentPtr + BitVec.ofNat 64 i
    s.context.scope address 8 (.Load .Data) ∧
    OrdinaryRead s.context.mapping s.context.entry address 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s.context.entry =
      .ok (.Virtaddr address) s.context.entry
  outputWord : ∀ i ∈ ([0, 8, 16, 24] : List Nat), i + 8 ≤ (key s.context).outputExtent →
    OrdinaryWordWrite s.context.entry (s.context.outputPtr + BitVec.ofNat 64 i)
      (s.context.physical + BitVec.ofNat 64 i)
  linked : LinkedCall .linuxRV load s.context.mapping.byteAt
    (fun address n => ∀ i, i < n → s.context.mapping.executable (address + BitVec.ofNat 64 i))
    ⟨s.context.outputPtr, (key s.context).outputExtent⟩

/-- A bijective labeling of the 64-bit physical byte indices by translating
the layout base to its granted physical base. Only the layout stores use
this label as an architectural virtual-to-physical correspondence. -/
def physicalIndex (c : Context) (label : Address) : Nat :=
  (c.physical + (label - c.outputPtr)).toNat

def registered : Machine .linuxRV where
  State := State
  image := fetchImage .linuxRV
  steps := offsets.length
  admitted := Entry
  publicKey := fun _ s => key s.context
  configBytes := fun s => byteAt s.context s.context.configPtr
  fetched := fun _ s trace t => t.context = s.context ∧ Fetched s.machine trace t.machine
  statusWord := fun s => s.machine.regs.get? .x10
  read := fun s address => (s.machine.mem[physicalIndex s.context address]?).map UInt8.ofBitVec
  memoryFrame := fun s t => ∀ i, 2^64 ≤ i → t.machine.mem[i]? = s.machine.mem[i]?
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ControlsAgree s.machine t.machine

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.Layout.RISCV64
