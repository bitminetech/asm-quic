import Expected.QuicConnFindODCIDContract
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.ConnFindODCID.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

def executeSite : instruction → SailM ExecutionResult
  | .LOAD (off, src, dst, unsigned, width) => execute_LOAD off src dst unsigned width
  | .STORE (off, src, dst, width) => execute_STORE off src dst width
  | .RTYPE (src, first, dst, op) => execute_RTYPE src first dst op
  | .BTYPE (imm, src, first, op) => execute_BTYPE imm src first op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .ADDIW (imm, src, dst) => execute_ADDIW imm src dst
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def fetchOpcode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def observe (s : RAMMachine) (i : instruction) : List Event :=
  let access (kind : Access) (src : regidx) (off : BitVec 12) (width : Nat) :=
    match (rX_bits src).run s with
    | .ok base _ => [⟨kind,base + off.signExtend 64,width⟩]
    | _ => []
  match i with
  | .LOAD (off, src, _, _, width) => access .read src off width
  | .STORE (off, _, dst, width) => access .write dst off width
  | _ => []

inductive Fetched (target : Word) : RAMMachine → Trace → RAMMachine → Prop where
  | done (s : RAMMachine) (pc : s.regs.get? .PC = some target) : Fetched target s ⟨[],[]⟩ s
  | next {s next t : RAMMachine} {pc : Word} {i : instruction} {events : Trace}
      (atPC : s.regs.get? .PC = some pc) (notReturn : pc ≠ target)
      (loaded : fetchOpcode.run s = .ok (some i) s)
      (retired : (retireDecoded executeSite 4 i).run s = .ok true next)
      (remaining : Fetched target next events t) :
      Fetched target s ⟨⟨.fetch,pc,4⟩ :: events.fetches, observe s i ++ events.data⟩ t

def reader : Read LinuxMapping := ⟨LinuxMapping.byteAt⟩

structure Invocation where
  cpu : RAMMachine
  buffers : Buffers
  extents : Extents
  mapping : LinuxMapping
  stack : Word
  outputPhysical : Word

def key (load : Load .linuxRV) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry,s.buffers,s.stack,load.actualCall + 4,reader.path s.mapping s.buffers⟩

structure Entry (load : Load .linuxRV) (s : Invocation) where
  footprint : Nat → Prop
  accessScope : Word → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM s.cpu s.mapping footprint accessScope
  wordPlatform : StableWordRAM s.cpu footprint
  separatesOutput : ∀ i, i < 8 → ¬ footprint (s.outputPhysical + BitVec.ofNat 64 i).toNat
  physicalExtent : (Quic.Baseline.Region.mk s.outputPhysical 8).Valid
  layout : Layout reader s.mapping s.buffers s.extents
    ⟨load.actualEntry,(image .linuxRV).length⟩ ⟨s.stack,0⟩
  pc : s.cpu.regs.get? .PC = some load.actualEntry
  pcAligned : load.actualEntry.toNat % 4 = 0
  cid : s.cpu.regs.get? .x10 = some s.buffers.cid
  socket : s.cpu.regs.get? .x11 = some s.buffers.socket
  address : s.cpu.regs.get? .x12 = some s.buffers.address
  node : s.cpu.regs.get? .x13 = some s.buffers.node
  capacity : s.cpu.regs.get? .x14 = some s.buffers.capacity
  output : s.cpu.regs.get? .x15 = some s.buffers.output
  link : s.cpu.regs.get? .x1 = some (load.actualCall + 4)
  stackReg : s.cpu.regs.get? .x2 = some s.stack
  stackAligned : s.stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access (load.actualCall + 4) 0 = 0#1
  returnSeparate : ∀ i, i < (image .linuxRV).length →
    load.actualCall + 4 ≠ load.actualEntry + BitVec.ofNat 64 i
  misa : s.cpu.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.cpu.regs.get? .senvcfg = some 0#64
  machine : s.cpu.regs.get? .menvcfg = some 0#64
  privilege : s.cpu.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Word, s.cpu.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run s.cpu = .ok m s.cpu
  codeBytes : ∀ i : Fin (image .linuxRV).length,
    s.mapping.byteAt (load.actualEntry + BitVec.ofNat 64 i.val) = (image .linuxRV)[i].toBitVec
  code : ∀ off ∈ offsets .linuxRV,
    let addr := load.actualEntry + BitVec.ofNat 64 off
    accessScope addr 4 (.InstructionFetch ()) ∧
      (∀ i, i < 4 → s.mapping.executable (addr + BitVec.ofNat 64 i)) ∧
      OrdinaryRead s.mapping s.cpu addr 4 (.InstructionFetch ())
  readable : ∀ reg ∈ s.buffers.inputRegions s.extents,
    ∀ offset width, (width = 4 ∨ width = 8) → offset % width = 0 → offset + width ≤ reg.size →
    let addr := reg.base + BitVec.ofNat 64 offset
    accessScope addr width (.Load .Data) ∧
      (∀ i, i < width → s.mapping.readable (addr + BitVec.ofNat 64 i)) ∧
      OrdinaryRead s.mapping s.cpu addr width (.Load .Data) ∧
      (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s.cpu = .ok (.Virtaddr addr) s.cpu
  writable : OrdinaryWordWrite s.cpu s.buffers.output s.outputPhysical
  linked : Linked .linuxRV load s.mapping.byteAt
    (fun a n => ∀ i, i < n → s.mapping.executable (a + BitVec.ofNat 64 i))

def registered : Machine .linuxRV where
  State := Invocation
  Memory := Std.ExtHashMap Nat (BitVec 8)
  admitted := fun load s => Nonempty (Entry load s)
  publicView := key
  inputExtents := Invocation.extents
  completed := fun load s tr t =>
    t = {s with cpu := t.cpu} ∧ Fetched (load.actualCall + 4) s.cpu tr t.cpu
  memory := fun s => s.cpu.mem
  answer := fun s => reader.answer s.mapping s.buffers
  store := fun s value => (patchWord s.cpu s.outputPhysical value).mem
  outputByte := fun s t i => t.cpu.mem[(s.outputPhysical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.outputPhysical + BitVec.ofNat 64 i).toNat) →
    t.cpu.mem[a]? = s.cpu.mem[a]?
  status := fun s => s.cpu.regs.get? .x10
  returned := fun load s t =>
    t.cpu.regs.get? .PC = some (load.actualCall + 4) ∧ ControlsAgree s.cpu t.cpu

def LinuxExpected : Prop := Quic.Baseline.Equal registered.Requirements

end Quic.ConnFindODCID.RISCV64
