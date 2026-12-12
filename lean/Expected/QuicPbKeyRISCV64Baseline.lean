import Models.QuicPbKeyRISCV64

noncomputable section
namespace Quic.PbKey.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Address → Address
  footprint : Nat → Prop
  span : Address
  countPointer : Address
  output : Address
  stack : Address

def liveByte (s : Guest) (m : RAMMachine) (a : Address) : BitVec 8 :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def before (s : Guest) := liveByte s s.machine

def liveMapping (s : Guest) (m : RAMMachine) : LinuxMapping :=
  { s.mapping with byteAt := liveByte s m }

def word (s : Guest) (a : Address) : BitVec 64 :=
  mappedBytes (liveMapping s s.machine) a 8

def Guest.count (s : Guest) : Nat := (word s s.countPointer).toNat

def input (s : Guest) : List UInt8 := slice (before s) s.span s.count

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, s.span, s.countPointer, s.output, s.stack, callReturn l,
    s.count, slice (before s) s.span (min s.count 4)⟩

structure ReadGrant (s : Guest) (m : RAMMachine) (a : Address) (w : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  granted : OrdinaryRead (liveMapping s m) m a w (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall = linkedCall .linuxRV
  geometry : EntryGeometry .linuxRV (key l s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (callReturn l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  atSpan : s.machine.regs.get? .x10 = some s.span
  atCount : s.machine.regs.get? .x11 = some s.countPointer
  atOutput : s.machine.regs.get? .x12 = some s.output
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∀ t, ControlsAgree s.machine t →
    ∃ mode, (LeanRV64D.Functions.translationMode .User).run t = .ok mode t
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : s.stack.toNat % 16 = 0
  returnAligned : (callReturn l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (callReturn l)
  returnOutside : ¬ (region l.actualEntry 72).Contains (callReturn l)
  fetch : ∀ t, ProtectedFrame s.footprint s.machine t → ∀ j ∈ sites,
    InitialFetchGranules s.mapping t (address l.actualEntry j) (halfword j) (halfword (j + 2))
  countRead : ∀ t, ProtectedFrame s.footprint s.machine t → ReadGrant s t s.countPointer 8
  spanRead : ∀ t, ProtectedFrame s.footprint s.machine t →
    ∀ j < s.count, ReadGrant s t (address s.span j) 1
  store : ∀ t, ProtectedFrame s.footprint s.machine t → ∀ j < 3,
    OrdinaryWordWrite t (address s.output (8 * j)) (address (s.physicalAt s.output) (8 * j))
  physicalOutput : ∀ j < 24,
    s.physicalAt (address s.output j) = address (s.physicalAt s.output) j
  outputUnprotected : ∀ j < 24, ¬ s.footprint (address (s.physicalAt s.output) j).toNat
  outputNoSynonym : ∀ a, ¬ (region s.output 24).Contains a →
    ∀ j < 24, s.physicalAt a ≠ address (s.physicalAt s.output) j

def traceSites : Route → List (Nat × Location)
  | .short =>
    [(0, .count), (2, .none), (4, .none), (66, .none), (68, .none)]
  | .typeTag =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (66, .none), (68, .none)]
  | .typeVarint =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (18, .header 1), (22, .none), (26, .none), (66, .none), (68, .none)]
  | .dataTag =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (18, .header 1), (22, .none), (26, .none), (30, .header 2), (34, .none), (36, .none),
     (66, .none), (68, .none)]
  | .dataVarint =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (18, .header 1), (22, .none), (26, .none), (30, .header 2), (34, .none), (36, .none),
     (40, .header 3), (44, .none), (66, .none), (68, .none)]
  | .dataExtent =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (18, .header 1), (22, .none), (26, .none), (30, .header 2), (34, .none), (36, .none),
     (40, .header 3), (44, .none), (48, .none), (50, .none), (66, .none), (68, .none)]
  | .accepted =>
    [(0, .count), (2, .none), (4, .none), (8, .header 0), (12, .none), (14, .none),
     (18, .header 1), (22, .none), (26, .none), (30, .header 2), (34, .none), (36, .none),
     (40, .header 3), (44, .none), (48, .none), (50, .none), (54, .output 0), (56, .output 1),
     (60, .output 2), (62, .none), (64, .none)]

def trace (p : Public) : List Access := (traceSites p.route).map (observedAt p)

def registered : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := key
  input := input
  run := fun l s events t => (∃ m, t = {s with machine := m} ∧
    Executes events s.machine m ∧ m.regs.get? .PC = some (callReturn l)) ∧
    (∀ e ∈ events, e.pc ≠ callReturn l)
  trace := trace
  before := before
  word := word
  status := fun s => (s.machine.regs.get? .x10).getD 0
  abi := fun l s t => t.machine.regs.get? .PC = some (callReturn l) ∧
    ControlsAgree s.machine t.machine
  permissions := fun s t => ControlsAgree s.machine t.machine ∧
    ∀ i, s.footprint i → s.machine.mem[i]? = t.machine.mem[i]?
  bound := fun _ => 21
  ordinary := fun base => sites.map (address base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.PbKey.RISCV64
