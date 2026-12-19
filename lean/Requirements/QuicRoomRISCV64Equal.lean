import Models.QuicRoomRISCV64
import Expected.QuicRoomContract
import Proofs.Baseline

noncomputable section
namespace Quic.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def imageHalf (offset : Nat) : BitVec 16 :=
  byteImage[offset + 1]!.toBitVec ++ byteImage[offset]!.toBitVec

def highHalf (offset : Nat) : BitVec 16 := imageHalf (offset + 2)

structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  actionsReg : p.entry.regs.get? .x10 = some p.actions
  reserveReg : p.entry.regs.get? .x11 = some p.reserveInput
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
  actionsAligned : p.actions.toNat % 8 = 0
  reserveAligned : p.reserveInput.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  actionsExtent : (Quic.Baseline.Region.mk p.actions 24).Valid
  reserveExtent : (Quic.Baseline.Region.mk p.reserveInput 8).Valid
  outputExtent : (Quic.Baseline.Region.mk p.output 8).Valid
  codeExtent : (Quic.Baseline.Region.mk p.pc byteImage.length).Valid
  inputReadable : ∀ i, i < 24 → mapping.readable (p.actions + BitVec.ofNat 64 i)
  reserveReadable : ∀ i, i < 8 → mapping.readable (p.reserveInput + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 8 → j < 24 →
    p.output + BitVec.ofNat 64 i ≠ p.actions + BitVec.ofNat 64 j
  outputReserve : ∀ i j, i < 8 → j < 8 →
    p.output + BitVec.ofNat 64 i ≠ p.reserveInput + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 8 → j < byteImage.length →
    p.output + BitVec.ofNat 64 i ≠ p.pc + BitVec.ofNat 64 j
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (highHalf i)
  loadScope : ∀ a : Address, a = p.actions ∨ a = p.actions + 16#64 ∨ a = p.reserveInput →
    scope a 8 (.Load .Data)
  load : ∀ a : Address, a = p.actions ∨ a = p.actions + 16#64 ∨ a = p.reserveInput →
    OrdinaryRead mapping p.entry a 8 (.Load .Data)
  unmasked : ∀ a : Address, a = p.actions ∨ a = p.actions + 16#64 ∨ a = p.reserveInput →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run p.entry =
      .ok (.Virtaddr a) p.entry
  size : p.size = mappedBytes mapping p.actions 8
  count : p.count = mappedBytes mapping (p.actions + 16#64) 8
  reserve : p.reserve = mappedBytes mapping p.reserveInput 8
  header : 24 ≤ p.size.toNat
  packed : p.count.toNat ≤ p.size.toNat - 24
  offset : mappedBytes mapping (p.actions + 8#64) 8 = 24
  output : OrdinaryWordWrite p.entry p.output p.physical

open Quic.Put24.Contract Quic.Room.Registered

structure State where
  context : Context
  machine : RAMMachine

structure LoadedEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  link : s.context.p.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 8).Valid
  continuationExecutable : ∀ i, i < 4 → s.context.mapping.executable
    (load.actualCall + 4 + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.context.p.output 8).Disjoint ⟨load.actualCall, 8⟩

def observedTrace (s : State) : List TraceEvent :=
  (List.range 12).map fun i =>
    ((observedPC i s.machine).getD 0,
     if i = 0 then (observedReg i s.machine .x10).map (·, 8)
     else if i = 2 then (observedReg i s.machine .x10).map (· + 16#64, 8)
     else if i = 4 then (observedReg i s.machine .x11).map (·, 8)
     else none,
     if i = 9 then (observedReg i s.machine .x12).map (·, 8) else none)

def registered : Machine .linuxRV where
  State := State
  Memory := _
  image := byteImage
  admitted := LoadedEntry
  publicKey := fun load s =>
    ⟨load.actualEntry, s.context.p.actions, s.context.p.reserveInput,
      s.context.p.output, s.context.stack, load.actualCall + 4⟩
  fetched := fun _ s es t => t.context = s.context ∧
    (retireSteps 12).run s.machine = .ok true t.machine ∧ es = observedTrace s
  fetches := fun _ es => es.map fun e => ⟨.fetch, e.1, 4⟩
  size := fun s => mappedBytes s.context.mapping s.context.p.actions 8
  count := fun s => mappedBytes s.context.mapping (s.context.p.actions + 16#64) 8
  reserve := fun s => mappedBytes s.context.mapping s.context.p.reserveInput 8
  memory := fun s => s.machine.mem
  store := fun s word => (patchWord s.machine s.context.p.physical word).mem
  outputByte := fun s t i => t.machine.mem[(s.context.p.physical + BitVec.ofNat 64 i).toNat]?
  status := fun s => s.machine.regs.get? .x10
  returned := fun load s t => t.machine.regs.get? .PC = some (load.actualCall + 4) ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x13 →
      reg ≠ .x14 → reg ≠ .x15 → t.machine.regs.get? reg = s.machine.regs.get? reg

def LinuxExpected : Prop := Baseline.Equal registered.Requirements

end Quic.Room.RISCV64
