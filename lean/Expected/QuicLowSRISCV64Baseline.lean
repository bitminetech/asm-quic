import Models.QuicLowSRISCV64

noncomputable section
namespace Quic.LowS.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Address → Address
  footprint : Nat → Prop
  buffer : Address
  stack : Address

def before (s : Guest) (a : Address) : BitVec 8 :=
  (s.machine.mem[(s.physicalAt a).toNat]?).getD 0

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, s.buffer, s.stack, callReturn l, snapshot (before s) s.buffer⟩

def ConstantRead (l : Load .linuxRV) (a : Address) (w : Nat) : Prop :=
  w = 1 ∧ ∃ i < 64, a = address l.actualEntry (halfOffset + i)

def Scope (l : Load .linuxRV) (a : Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  (kind = .InstructionFetch () ∧
    ((∃ j ∈ sites, a = address l.actualEntry j ∧ (w = 2 ∨ w = 4)) ∨
     ∃ j ∈ sites, a = address l.actualEntry j + 2 ∧ w = 2)) ∨
  kind = .Load .Data ∧ ConstantRead l a w

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (a : Address) (w : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  granted : OrdinaryRead mapping s a w (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall = linkedCall .linuxRV
  geometry : EntryGeometry .linuxRV (key l s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (callReturn l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  atBuffer : s.machine.regs.get? .x10 = some s.buffer
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∃ m, (LeanRV64D.Functions.translationMode .User).run s.machine = .ok m s.machine
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : s.stack.toNat % 16 = 0
  returnAligned : (callReturn l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (callReturn l)
  fetch : ∀ j ∈ sites, InitialFetchGranules s.mapping s.machine (address l.actualEntry j)
    (halfword j) (halfword (j + 2))
  tableRead : ∀ i < 64, ReadGrant s.mapping s.machine (address l.actualEntry (halfOffset + i)) 1
  tableBytes : ∀ i < 64, s.mapping.byteAt (address l.actualEntry (halfOffset + i)) =
    (halfBytes ++ orderBytes)[i]!
  wordRead : ∀ i < 4, ReadGrant s.mapping s.machine (address s.buffer (8 * i)) 8
  inputBytes : ∀ i < 32, s.mapping.byteAt (address s.buffer i) = before s (address s.buffer i)
  byteRead : ∀ i < 32, ReadGrant s.mapping s.machine (address s.buffer i) 1
  store : ∀ i < 32, OrdinaryByteWrite s.machine (address s.buffer i)
    (address (s.physicalAt s.buffer) i)
  stable : StableOrdinaryRAM s.machine s.mapping s.footprint (Scope l)
  stableByte : ∀ i < 32, StableOrdinaryRAM s.machine s.mapping
    (fun p => s.footprint p ∨ p = (s.physicalAt (address s.buffer i)).toNat)
    (fun a w acc => a = address s.buffer i ∧ w = 1 ∧ acc = .Load .Data)
  stableWord : StableOrdinaryRAM s.machine s.mapping
    (fun p => s.footprint p ∨ ∃ i < 32, p = (s.physicalAt (address s.buffer i)).toNat)
    (fun a w acc => (∃ i < 4, a = address s.buffer (8 * i)) ∧ w = 8 ∧ acc = .Load .Data)
  physicalBuffer : ∀ i < 32,
    s.physicalAt (address s.buffer i) = address (s.physicalAt s.buffer) i
  bufferUnprotected : ∀ i < 32, ¬ s.footprint (address (s.physicalAt s.buffer) i).toNat
  bufferNoSynonym : ∀ a, ¬ (region s.buffer 32).Contains a →
    ∀ i < 32, s.physicalAt a ≠ address (s.physicalAt s.buffer) i

def registered : Model .linuxRV where
  State := Guest
  image := image ++ (halfBytes ++ orderBytes).map UInt8.ofBitVec
  entry := Loaded
  key := key
  run := fun l s events t => (∃ m, t = {s with machine := m} ∧
    Executes events s.machine m ∧ m.regs.get? .PC = some (callReturn l)) ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  before := before
  status := fun s => (s.machine.regs.get? .x10).getD 0
  abi := fun l s t => t.machine.regs.get? .PC = some (callReturn l) ∧
    ControlsAgree s.machine t.machine
  permissions := fun s t => ProtectedFrame s.footprint s.machine t.machine
  bound := 32 + 32 * 10 + 32 * 9 + 32 * 10
  ordinary := fun base => sites.map (address base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.LowS.RISCV64
