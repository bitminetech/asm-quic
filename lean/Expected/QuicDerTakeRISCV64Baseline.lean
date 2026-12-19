import Models.QuicDerTakeRISCV64

noncomputable section
namespace Quic.DerTake.RISCV64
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
  tagPointer : Address
  output : Address
  stack : Address

def before (s : Guest) (a : Address) : BitVec 8 :=
  (s.machine.mem[(s.physicalAt a).toNat]?).getD 0

def word (s : Guest) (a : Address) : BitVec 64 :=
  mappedBytes {s.mapping with byteAt := before s} a 8

def Guest.count (s : Guest) : Nat := (mappedBytes s.mapping s.countPointer 8).toNat

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, s.span, s.countPointer, s.tagPointer, UInt64.ofBitVec (mappedBytes s.mapping s.tagPointer 8), s.output, s.stack, callReturn l,
    slice s.mapping.byteAt s.span s.count⟩

def Scope (l : Load .linuxRV) (s : Guest) (a : Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  (kind = .InstructionFetch () ∧
    ((∃ j ∈ sites, a = address l.actualEntry j ∧ (w = 2 ∨ w = 4)) ∨
     ∃ j ∈ sites, a = address l.actualEntry j + 2 ∧ w = 2)) ∨
  kind = .Load .Data ∧ (a = s.countPointer ∧ w = 8 ∨ a = s.tagPointer ∧ w = 8 ∨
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
  atTag : s.machine.regs.get? .x11 = some s.tagPointer
  atCount : s.machine.regs.get? .x12 = some s.countPointer
  atOutput : s.machine.regs.get? .x13 = some s.output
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
  returnOutside : ¬ (region l.actualEntry 176).Contains (callReturn l)
  fetch : ∀ j ∈ sites, InitialFetchGranules s.mapping s.machine (address l.actualEntry j)
    (halfword j) (halfword (j + 2))
  tagRead : ReadGrant s.mapping s.machine s.tagPointer 8
  countRead : ReadGrant s.mapping s.machine s.countPointer 8
  spanRead : ∀ j < s.count, ReadGrant s.mapping s.machine (address s.span j) 1
  store : ∀ j < 3, OrdinaryWordWrite s.machine (address s.output (8 * j))
    (address (s.physicalAt s.output) (8 * j))
  stableRead : StableOrdinaryRAM s.machine s.mapping s.footprint (Scope l s)
  stableWrite : StableWordRAM s.machine s.footprint
  physicalOutput : ∀ j < 24,
    s.physicalAt (address s.output j) = address (s.physicalAt s.output) j
  outputUnprotected : ∀ j < 24, ¬ s.footprint (address (s.physicalAt s.output) j).toNat
  outputNoSynonym : ∀ a, ¬ (region s.output 24).Contains a →
    ∀ j < 24, s.physicalAt a ≠ address (s.physicalAt s.output) j

def traceSites : Route → List (Nat × Location)
  | .emptyHeader =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (168, .none), (172, .none)]
  | .zeroTag =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (168, .none), (172, .none)]
  | .highTag =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (168, .none), (172, .none)]
  | .tagMismatch =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .tag),
     (44, .none), (168, .none), (172, .none)]
  | .badLength =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (72, .none),
     (76, .none), (168, .none), (172, .none)]
  | .short false =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (140, .none), (144, .none), (168, .none),
     (172, .none)]
  | .short true =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (140, .none), (144, .none), (148, .output 0),
     (152, .output 1), (156, .output 2), (160, .none), (164, .none)]
  | .missingOne =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (116, .none),
     (120, .none), (168, .none), (172, .none)]
  | .nonminimalOne =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (116, .none),
     (120, .none), (124, .der 2), (128, .none), (132, .none), (168, .none),
     (172, .none)]
  | .longOne false =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (116, .none),
     (120, .none), (124, .der 2), (128, .none), (132, .none), (136, .none),
     (140, .none), (144, .none), (168, .none), (172, .none)]
  | .longOne true =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (116, .none),
     (120, .none), (124, .der 2), (128, .none), (132, .none), (136, .none),
     (140, .none), (144, .none), (148, .output 0), (152, .output 1), (156, .output 2),
     (160, .none), (164, .none)]
  | .missingTwo =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (72, .none),
     (76, .none), (80, .none), (84, .none), (168, .none), (172, .none)]
  | .leadingZero =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (72, .none),
     (76, .none), (80, .none), (84, .none), (88, .der 2), (92, .none),
     (168, .none), (172, .none)]
  | .longTwo false =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (72, .none),
     (76, .none), (80, .none), (84, .none), (88, .der 2), (92, .none),
     (96, .der 3), (100, .none), (104, .none), (108, .none), (112, .none),
     (140, .none), (144, .none), (168, .none), (172, .none)]
  | .longTwo true =>
    [(0, .none), (4, .count), (8, .none), (12, .none), (16, .none), (20, .der 0), (24, .none),
     (28, .none), (32, .none), (36, .none), (40, .tag), (44, .none), (48, .der 1), (52, .none),
     (56, .none), (60, .none), (64, .none), (68, .none), (72, .none),
     (76, .none), (80, .none), (84, .none), (88, .der 2), (92, .none),
     (96, .der 3), (100, .none), (104, .none), (108, .none), (112, .none),
     (140, .none), (144, .none), (148, .output 0), (152, .output 1), (156, .output 2),
     (160, .none), (164, .none)]

def trace (p : Public) : List Access :=
  (traceSites (route ⟨p.bytes.toArray⟩ p.expectedTag)).map (observedAt p)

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
  bound := fun _ => 44
  ordinary := fun base => sites.map (address base)

  safe := Safe .linuxRV

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.DerTake.RISCV64
