import Models.QuicDerNextRISCV64

noncomputable section
namespace Quic.DerNext.RISCV64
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

def before (s : Guest) (a : Address) : BitVec 8 :=
  (s.machine.mem[(s.physicalAt a).toNat]?).getD 0

def word (s : Guest) (a : Address) : BitVec 64 :=
  mappedBytes {s.mapping with byteAt := before s} a 8

def Guest.count (s : Guest) : Nat := (mappedBytes s.mapping s.countPointer 8).toNat

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, s.span, s.countPointer, s.output, s.stack, callReturn l,
    slice s.mapping.byteAt s.span s.count⟩

def Scope (l : Load .linuxRV) (s : Guest) (a : Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  (kind = .InstructionFetch () ∧
    ((∃ j ∈ sites, a = address l.actualEntry j ∧ (w = 2 ∨ w = 4)) ∨
     ∃ j ∈ sites, a = address l.actualEntry j + 2 ∧ w = 2)) ∨
  kind = .Load .Data ∧ (a = s.countPointer ∧ w = 8 ∨
    ∃ j < s.count, a = address s.span j ∧ w = 1)

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (a : Address) (w : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  granted : OrdinaryRead mapping s a w (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = address (linkedEntry .linuxRV) 8 ∧ l.linkedCall ∈ linkedCalls .linuxRV
  geometry : EntryGeometry .linuxRV (key l s)
  atPC : s.machine.regs.get? .PC = some l.actualEntry
  atLink : s.machine.regs.get? .x1 = some (callReturn l)
  atStack : s.machine.regs.get? .x2 = some s.stack
  atSpan : s.machine.regs.get? .x10 = some s.span
  atCount : s.machine.regs.get? .x11 = some s.countPointer
  atOutput : s.machine.regs.get? .x12 = some s.output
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
  returnOutside : ¬ (region l.actualEntry 160).Contains (callReturn l)
  fetch : ∀ j ∈ sites, InitialFetchGranules s.mapping s.machine (address l.actualEntry j)
    (halfword j) (halfword (j + 2))
  countRead : ReadGrant s.mapping s.machine s.countPointer 8
  spanRead : ∀ j < s.count, ReadGrant s.mapping s.machine (address s.span j) 1
  store : ∀ j < 3, OrdinaryWordWrite s.machine (address s.output (8 * j))
    (s.physicalAt (address s.output (8 * j)))
  stableRead : StableOrdinaryRAM s.machine s.mapping s.footprint (Scope l s)
  stableWrite : StableWordRAM s.machine s.footprint
  -- Each SD needs a linear word. Adjacent virtual words may cross a page boundary.
  physicalOutput : ∀ j < 3, ∀ i < 8,
    s.physicalAt (address (address s.output (8*j)) i) =
      address (s.physicalAt (address s.output (8*j))) i
  outputUnprotected : ∀ j < 3, ∀ i < 8,
    ¬ s.footprint (address (s.physicalAt (address s.output (8*j))) i).toNat
  outputNoSynonym : ∀ a, ∀ j < 3, ∀ i < 8,
    s.physicalAt a = address (s.physicalAt (address s.output (8*j))) i →
      a = address (address s.output (8*j)) i

def traceSites : Route → List (Nat × Location)
  | .emptyHeader =>
    [(0, .count), (4, .none), (8, .none), (152, .none), (156, .none)]
  | .zeroTag =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (152, .none), (156, .none)]
  | .highTag =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (152, .none), (156, .none)]
  | .badLength =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (152, .none), (156, .none)]
  | .short false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (124, .none), (128, .none), (152, .none),
     (156, .none)]
  | .short true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (124, .none), (128, .none), (132, .output 0),
     (136, .output 1), (140, .output 2), (144, .none), (148, .none)]
  | .missingOne =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (100, .none),
     (104, .none), (152, .none), (156, .none)]
  | .nonminimalOne =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (100, .none),
     (104, .none), (108, .der 2), (112, .none), (116, .none), (152, .none),
     (156, .none)]
  | .longOne false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (100, .none),
     (104, .none), (108, .der 2), (112, .none), (116, .none), (120, .none),
     (124, .none), (128, .none), (152, .none), (156, .none)]
  | .longOne true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (100, .none),
     (104, .none), (108, .der 2), (112, .none), (116, .none), (120, .none),
     (124, .none), (128, .none), (132, .output 0), (136, .output 1), (140, .output 2),
     (144, .none), (148, .none)]
  | .missingTwo =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (152, .none), (156, .none)]
  | .leadingZero =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (152, .none), (156, .none)]
  | .longTwo false =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (80, .der 3), (84, .none), (88, .none), (92, .none), (96, .none),
     (124, .none), (128, .none), (152, .none), (156, .none)]
  | .longTwo true =>
    [(0, .count), (4, .none), (8, .none), (12, .der 0), (16, .none),
     (20, .none), (24, .none), (28, .none), (32, .der 1), (36, .none),
     (40, .none), (44, .none), (48, .none), (52, .none), (56, .none),
     (60, .none), (64, .none), (68, .none), (72, .der 2), (76, .none),
     (80, .der 3), (84, .none), (88, .none), (92, .none), (96, .none),
     (124, .none), (128, .none), (132, .output 0), (136, .output 1), (140, .output 2),
     (144, .none), (148, .none)]

def trace (p : Public) : List Access :=
  (traceSites (route ⟨p.bytes.toArray⟩)).map (observedAt p)

def registered : Model .linuxRV where
  State := Guest
  image := image
  entry := Loaded
  key := key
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
  bound := fun _ => 42
  ordinary := fun base => sites.map (address base)
  safe := Safe .linuxRV

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.DerNext.RISCV64
