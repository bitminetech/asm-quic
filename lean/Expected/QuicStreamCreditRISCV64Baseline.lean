import Models.QuicStreamCreditRISCV64

set_option maxHeartbeats 2500000
noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Baseline
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Baseline.Address → Baseline.Address
  footprint : Nat → Prop
  buffers : Buffers
  stack : Baseline.Address

def byte (s : Guest) (a : Baseline.Address) : BitVec 8 :=
  (s.machine.mem[(s.physicalAt a).toNat]?).getD 0

def word (s : Guest) (a : Baseline.Address) : BitVec 64 :=
  mappedBytes {s.mapping with byteAt := byte s} a 8

def publicKey (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, returnPC l, s.stack, s.buffers,
    readState (mappedBytes s.mapping · 8) s.buffers,
    readWindows (mappedBytes s.mapping · 8) s.buffers⟩

def FetchScope (l : Load .linuxRV) (a : Baseline.Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  kind = .InstructionFetch () ∧
    ((∃ j ∈ sites, a = address l.actualEntry j ∧ (w = 2 ∨ w = 4)) ∨
     ∃ j ∈ sites, a = address l.actualEntry j + 2 ∧ w = 2)

/-- Only the word currently being loaded joins the protected footprint.
Earlier stores may have modified other words in either slot. -/
def ReadWordFootprint (s : Guest) (a : Baseline.Address) (i : Nat) : Prop :=
  s.footprint i ∨ ∃ j < 8, i = (s.physicalAt (address a j)).toNat

def ReadWordScope (word : Baseline.Address) (a : Baseline.Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  a = word ∧ w = 8 ∧ kind = .Load .Data

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (a : Baseline.Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  granted : OrdinaryRead mapping s a 8 (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  geometry : Geometry .linuxRV (publicKey l s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (returnPC l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  atConfig : s.machine.regs.get? .x10 = some s.buffers.config
  atConnection : s.machine.regs.get? .x11 = some s.buffers.connection
  atStream : s.machine.regs.get? .x12 = some s.buffers.stream
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Baseline.Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∃ m, (LeanRV64D.Functions.translationMode .User).run s.machine = .ok m s.machine
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : s.stack.toNat % 16 = 0
  returnAligned : (returnPC l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (returnPC l)
  returnOutside : ¬ (codeRegion .linuxRV (publicKey l s)).Contains (returnPC l)
  fetch : ∀ j ∈ sites, InitialFetchGranules s.mapping s.machine (address l.actualEntry j)
    (halfword j) (halfword (j + 2))
  dataRead : ∀ a ∈ readAddresses s.buffers, ReadGrant s.mapping s.machine a
  dataWrite : ∀ a ∈ writeAddresses s.buffers, OrdinaryWordWrite s.machine a (s.physicalAt a)
  stableRead : StableOrdinaryRAM s.mapping s.footprint (FetchScope l)
  stableData : ∀ a ∈ readAddresses s.buffers,
    StableOrdinaryRAM s.mapping (ReadWordFootprint s a) (ReadWordScope a)
  stableWrite : StableWordRAM s.footprint
  mappingRead : ∀ a ∈ readAddresses s.buffers, ∀ j < 8,
    s.mapping.byteAt (address a j) = byte s (address a j)
  physicalWrite : ∀ a ∈ writeAddresses s.buffers, ∀ j < 8,
    s.physicalAt (address a j) = address (s.physicalAt a) j
  writableUnprotected : ∀ a ∈ writeAddresses s.buffers, ∀ j < 8,
    ¬ s.footprint (address (s.physicalAt a) j).toNat
  writableNoSynonym : ∀ a ∈ writeAddresses s.buffers, ∀ i,
    ¬ (Region.mk a 8).Contains i →
    ∀ j < 8, s.physicalAt i ≠ address (s.physicalAt a) j

def preserved (s t : Guest) : Prop :=
  ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 →
    r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
    s.machine.regs.get? r = t.machine.regs.get? r

def registered : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := publicKey
  run := fun l s events t => (∃ m, t = {s with machine := m} ∧
    Executes events s.machine m ∧ m.regs.get? .PC = some (returnPC l)) ∧
    (∀ e ∈ events, e.pc ≠ returnPC l)
  byte := byte
  word := word
  status := fun s => (s.machine.regs.get? .x10).getD 0
  abi := fun l s t => t.machine.regs.get? .PC = some (returnPC l) ∧ preserved s t
  permissions := fun s t => ControlsAgree s.machine t.machine ∧
    ∀ i, s.footprint i → s.machine.mem[i]? = t.machine.mem[i]?
  effects := fun s t => ControlsAgree s.machine t.machine

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.StreamCredit.RISCV64
