import Models.QuicSigalgsOkRISCV64

noncomputable section
namespace Quic.SigalgsOk.RISCV64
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
    s.count, input s⟩

structure ReadGrant (s : Guest) (m : RAMMachine) (a : Address) (w : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  granted : OrdinaryRead (liveMapping s m) m a w (.Load .Data)

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ ∃ caller, l.linkedCall = linkedCall .linuxRV caller
  callerBytes : LoadedCaller l (before s)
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
  returnOutside : ¬ (region l.actualEntry 82).Contains (callReturn l)
  fetch : ∀ t, ProtectedFrame s.footprint s.machine t → ∀ j ∈ sites,
    InitialFetchGranules s.mapping t (address l.actualEntry j) (halfword j) (halfword (j + 2))
  countRead : ∀ t, ProtectedFrame s.footprint s.machine t → ReadGrant s t s.countPointer 8
  spanRead : ∀ t, ProtectedFrame s.footprint s.machine t →
    ∀ j < s.count, ReadGrant s t (address s.span j) 1
  store : ∀ t, ProtectedFrame s.footprint s.machine t →
    OrdinaryWordWrite t s.output (s.physicalAt s.output)
  physicalOutput : ∀ j < 8,
    s.physicalAt (address s.output j) = address (s.physicalAt s.output) j
  outputUnprotected : ∀ j < 8, ¬ s.footprint (address (s.physicalAt s.output) j).toNat
  outputNoSynonym : ∀ a, ¬ (region s.output 8).Contains a →
    ∀ j < 8, s.physicalAt a ≠ address (s.physicalAt s.output) j

def fetchWidth (offset : Nat) : Nat :=
  if offset % 4 = 0 ∨ isRVC (halfword offset) = false then 4 else 2

def event (p : Public) (offset : Nat) (r w : Option (Address × Nat) := none) : Access :=
  ⟨address p.entry offset, fetchWidth offset, r, w⟩

def events (p : Public) (offsets : List Nat) : List Access :=
  offsets.map (fun i => event p i)

def readAt (p : Public) (i off : Nat) : Access :=
  event p i (some (address p.span off, 1))

def store (p : Public) : List Access :=
  [event p 72 none (some (p.output, 8)), event p 76, event p 78]

def scanTrace (p : Public) (off : Nat) : List UInt8 → List Access
  | hi :: lo :: rest =>
    event p 42 :: readAt p 44 off :: readAt p 48 (off+1) :: events p [52, 54] ++
      (if hi == 4 then events p [58, 60] else []) ++
      (if hi == 4 && lo == 3 then event p 70 :: store p
       else events p [64, 66] ++
        if rest.isEmpty then event p 68 :: store p else scanTrace p (off+2) rest)
  | _ => store p

def trace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) :: events p [2, 4, 6] ++
    if p.extent < 4 then store p else
      events p [10, 12, 14] ++ if 65535 < p.extent then store p else
        events p [18, 22] ++ if p.extent % 2 ≠ 0 then store p else
          readAt p 24 0 :: readAt p 28 1 :: events p [32, 34, 36, 38] ++
            match p.bytes with
            | hi :: lo :: rest =>
              if uint16 hi lo = rest.length then scanTrace p 2 rest else store p
            | _ => store p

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
  bound := fun n => 28 + 9 * (n / 2)
  ordinary := fun base => sites.map (address base)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.SigalgsOk.RISCV64
