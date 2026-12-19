import Models.QuicCertSpkiRISCV64

noncomputable section
namespace Quic.CertSpki.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Guest where
  machine : RAMMachine
  executable : Address → Prop
  readable : Address → Prop
  physicalAt : Address → Address
  footprint : Nat → Prop
  span : Address
  countPointer : Address
  output : Address
  stack : Address

def before (s : Guest) (a : Address) : BitVec 8 :=
  (s.machine.mem[(s.physicalAt a).toNat]?).getD 0

/-- This mapping's data always comes from the live guest RAM. The loader
supplies the address projection and access permissions. -/
def Guest.mapping (s : Guest) : LinuxMapping :=
  ⟨before s, s.executable, s.readable⟩

def word (s : Guest) (a : Address) : BitVec 64 :=
  mappedBytes s.mapping a 8

def Guest.count (s : Guest) : Nat := (mappedBytes s.mapping s.countPointer 8).toNat

def key (l : Load .linuxRV) (s : Guest) : Public :=
  ⟨l.actualEntry, s.span, s.countPointer, s.output, s.stack, callReturn l,
    s.count, slice s.mapping.byteAt s.span s.count⟩

def Scope (l : Load .linuxRV) (s : Guest) (a : Address) (w : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  (kind = .InstructionFetch () ∧
    ((∃ j ∈ sites, a = address l.actualEntry j ∧ (w = 2 ∨ w = 4)) ∨
     ∃ j ∈ sites, a = address l.actualEntry j + 2 ∧ w = 2)) ∨
  kind = .Load .Data ∧ (a = s.countPointer ∧ w = 8 ∨
    ∃ j, j + w ≤ s.count ∧ (j, w) ∈ [(0, 8), (8, 8), (16, 8), (24, 1), (8, 2)] ∧
      a = address s.span j)

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (a : Address) (w : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  granted : OrdinaryRead mapping s a w (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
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
  returnOutside : ¬ (region l.actualEntry 204).Contains (callReturn l)
  fetch : ∀ j ∈ sites, InitialFetchGranules s.mapping s.machine (address l.actualEntry j)
    (halfword j) (halfword (j + 2))
  countRead : ReadGrant s.mapping s.machine s.countPointer 8
  spanRead : ∀ j w, j + w ≤ s.count → (j, w) ∈ [(0, 8), (8, 8), (16, 8), (24, 1), (8, 2)] →
    ReadGrant s.mapping s.machine (address s.span j) w
  store : OrdinaryWordWrite s.machine s.output (s.physicalAt s.output)
  stableRead : StableOrdinaryRAM s.machine s.mapping s.footprint (Scope l s)
  stableWrite : StableWordRAM s.machine s.footprint
  physicalOutput : ∀ j < 8,
    s.physicalAt (address s.output j) = address (s.physicalAt s.output) j
  outputUnprotected : ∀ j < 8, ¬ s.footprint (address (s.physicalAt s.output) j).toNat
  outputNoSynonym : ∀ a, ¬ (region s.output 8).Contains a →
    ∀ j < 8, s.physicalAt a ≠ address (s.physicalAt s.output) j

def traceSites : Route → List (Nat × Location)
  | .wrongLength =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (136, .none), (140, .none),
     (192, .output), (196, .none), (200, .none)]
  | .p256Head =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .none),
     (48, .none), (192, .output), (196, .none), (200, .none)]
  | .p256Oid =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .none),
     (48, .none), (52, .oid 8 8), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .none), (76, .none), (80, .none), (192, .output), (196, .none), (200, .none)]
  | .p256Curve =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .none),
     (48, .none), (52, .oid 8 8), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .none), (76, .none), (80, .none), (84, .oid 16 8), (88, .none), (92, .none),
     (96, .none), (100, .none), (104, .none), (108, .none), (112, .none), (192, .output),
     (196, .none), (200, .none)]
  | .p256Tail =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .none),
     (48, .none), (52, .oid 8 8), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .none), (76, .none), (80, .none), (84, .oid 16 8), (88, .none), (92, .none),
     (96, .none), (100, .none), (104, .none), (108, .none), (112, .none), (116, .oid 24 1),
     (120, .none), (124, .none), (192, .output), (196, .none), (200, .none)]
  | .p256 =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (16, .oid 0 8), (20, .none),
     (24, .none), (28, .none), (32, .none), (36, .none), (40, .none), (44, .none),
     (48, .none), (52, .oid 8 8), (56, .none), (60, .none), (64, .none), (68, .none),
     (72, .none), (76, .none), (80, .none), (84, .oid 16 8), (88, .none), (92, .none),
     (96, .none), (100, .none), (104, .none), (108, .none), (112, .none), (116, .oid 24 1),
     (120, .none), (124, .none), (128, .none), (132, .none), (192, .output), (196, .none),
     (200, .none)]
  | .edHead =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (136, .none), (140, .none),
     (144, .oid 0 8), (148, .none), (152, .none), (156, .none), (160, .none), (164, .none),
     (168, .none), (172, .none), (192, .output), (196, .none), (200, .none)]
  | .edTail =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (136, .none), (140, .none),
     (144, .oid 0 8), (148, .none), (152, .none), (156, .none), (160, .none), (164, .none),
     (168, .none), (172, .none), (176, .oid 8 2), (180, .none), (184, .none), (192, .output),
     (196, .none), (200, .none)]
  | .ed =>
    [(0, .count), (4, .none), (8, .none), (12, .none), (136, .none), (140, .none),
     (144, .oid 0 8), (148, .none), (152, .none), (156, .none), (160, .none), (164, .none),
     (168, .none), (172, .none), (176, .oid 8 2), (180, .none), (184, .none), (188, .none),
     (192, .output), (196, .none), (200, .none)]

def trace (p : Public) : List Access :=
  (traceSites (route p.bytes)).map (observedAt p)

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
  bound := fun _ => 37
  ordinary := fun base => sites.map (address base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.CertSpki.RISCV64
