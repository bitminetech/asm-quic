import Models.RISCV64Resident
import Models.QuicDerIntGetRISCV64

noncomputable section
namespace Quic.DerIntGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  extents : Extents
  mapping : LinuxMapping
  physicalAt : Address → Address
  footprint : Nat → Prop

def liveByte (s : Guest) (m : RAMMachine) (a : Address) : BitVec 8 :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def view (s : Guest) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def word (s : Guest) (a : Address) : BitVec 64 :=
  mappedBytes (view s s.machine) a 8

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def key (l : Load .linuxRV) (s : Guest) : Public :=
  let r := reg s.machine
  let bounds := r .x11
  let count := (word s bounds).toNat
  ⟨l.actualEntry, r .x10, bounds, r .x12, r .x13, r .x2, callReturn l, count,
    (word s (address bounds 8)).toNat, (word s (address bounds 16)).toNat,
    (word s (address bounds 24)).toNat, slice (liveByte s s.machine) (r .x10) count⟩

def Writable (p : Public) (extents : Extents) (a : Address) : Prop :=
  (region p.next extents.next).Contains a ∨ (region p.magnitude extents.magnitude).Contains a

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  geometry : Geometry .linuxRV image.length (key l s) s.extents
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (callReturn l)
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16],
    (s.machine.regs.get? r).isSome
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∀ m, ControlsAgree s.machine m →
    ∃ mode, (LeanRV64D.Functions.translationMode .User).run m = .ok mode m
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : (key l s).stack.toNat % 16 = 0
  returnAligned : (callReturn l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (callReturn l)
  code : ∀ i < fetchBytes.length, liveByte s s.machine (address l.actualEntry i) = fetchBytes[i]! ∧
    s.footprint (s.physicalAt (address l.actualEntry i)).toNat
  fetch : ∀ m, ResidentFrame s.footprint s.machine m → ∀ j ∈ sites,
    InitialFetchGranules (view s m) m (address l.actualEntry j) (halfword j) (halfword (j + 2))
  boundsProtected : ∀ i < 32, s.footprint (s.physicalAt (address (key l s).bounds i)).toNat
  boundsRead : ∀ m, ResidentFrame s.footprint s.machine m → ∀ i < 4,
    let a := address (key l s).bounds (8 * i)
    OrdinaryRead (view s m) m a 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  inputProtected : ∀ i < s.extents.input, s.footprint (s.physicalAt (address (key l s).input i)).toNat
  inputRead : ∀ m, ResidentFrame s.footprint s.machine m → ∀ i < s.extents.input,
    let a := address (key l s).input i
    OrdinaryRead (view s m) m a 1 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  magnitudeWrite : ∀ m, ResidentFrame s.footprint s.machine m → ∀ i < s.extents.magnitude,
    let a := address (key l s).magnitude i
    OrdinaryByteWrite m a (s.physicalAt a)
  nextWrite : ∀ m, ResidentFrame s.footprint s.machine m → 8 ≤ s.extents.next →
    OrdinaryWordWrite m (key l s).next (s.physicalAt (key l s).next)
  nextPhysical : ∀ i < s.extents.next, i < 8 → s.physicalAt (address (key l s).next i) =
      address (s.physicalAt (key l s).next) i
  outputUnprotected : ∀ a, Writable (key l s) s.extents a → ¬ s.footprint (s.physicalAt a).toNat
  outputNoSynonym : ∀ a, Writable (key l s) s.extents a → ∀ other,
    s.physicalAt a = s.physicalAt other → a = other

def Frame (s t : Guest) : Prop :=
  ResidentFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def registered : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := key
  run := fun l s events t => t = {s with machine := t.machine} ∧
    Executes events s.machine t.machine ∧ t.machine.regs.get? .PC = some (callReturn l) ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  before := fun s => liveByte s s.machine
  word := word
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (callReturn l) ∧
    t.machine.regs.get? .nextPC = some (callReturn l) ∧ Frame s t
  permissions := fun s t => Frame s t
  ordinary := fun base => sites.map (address base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.DerIntGet.RISCV64
