import Models.RISCV64Resident
import Models.QuicDerSigGetRISCV64
import Expected.QuicDerSigGetBaseline
import Expected.QuicDerIntGetRISCV64Baseline

noncomputable section

namespace Quic.DerSigGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.DerIntGet (Access address region slice callReturn)
open Quic.DerIntGet.RISCV64 (reg)
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Invocation where
  machine : RAMMachine
  extents : Extents
  mapping : LinuxMapping
  physicalAt : Address → Address
  footprint : Nat → Prop

def liveByte (s : Invocation) (m : RAMMachine) (a : Address) : BitVec 8 :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def view (s : Invocation) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def word (s : Invocation) (a : Address) : BitVec 64 :=
  mappedBytes (view s s.machine) a 8

def key (l : Load .linuxRV) (s : Invocation) : Public :=
  let r := reg s.machine
  let bounds := r .x11
  let count := (word s bounds).toNat
  ⟨l.actualEntry, integerActual l, r .x10, bounds, r .x12, r .x13, r .x2, callReturn l,
    count, (word s (address bounds 8)).toNat, (word s (address bounds 16)).toNat,
    slice (liveByte s s.machine) (r .x10) count⟩

def CallFrame (s : Invocation) (m : RAMMachine) : Prop :=
  ResidentFrame s.footprint (put (put s.machine .x1 (reg m .x1)) .x2 (reg m .x2)) m

def Writable (p : Public) (e : Extents) (a : Address) : Prop :=
  (region p.found e.found).Contains a ∨ (region p.signature e.signature).Contains a ∨
    p.stackWritable.Contains a

def MappedRead (s : Invocation) (m : RAMMachine) (a : Address) (width : Nat) : Prop :=
  OrdinaryRead (view s m) m a width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m

structure Loaded (l : Load .linuxRV) (s : Invocation) : Prop where
  linked : Incoming l
  geometry : Geometry .linuxRV imageRISCV64.length Quic.DerIntGet.RISCV64.image.length
    (key l s) s.extents
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (callReturn l)
  registers : ∀ r ∈ [.x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16],
    (s.machine.regs.get? r).isSome
  mode : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, s.machine.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  translationMode : ∀ m, CallFrame s m →
    ∃ mode, (LeanRV64D.Functions.translationMode .User).run m = .ok mode m
  misa : s.machine.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  entryAligned : l.actualEntry.toNat % 4 = 0
  stackAligned : (key l s).sp.toNat % 16 = 0
  returnAligned : (callReturn l).toNat % 2 = 0
  returnExecutable : s.mapping.executable (callReturn l)
  continuationExecutable : ∀ j ∈ [128, 164], s.mapping.executable (address l.actualEntry j)
  wrapperCode : ∀ i < fetchBytes.length, let a := address l.actualEntry i
    liveByte s s.machine a = fetchBytes[i]! ∧ s.footprint (s.physicalAt a).toNat
  integerCode : ∀ i < Quic.DerIntGet.RISCV64.fetchBytes.length,
    let a := address (integerActual l) i
    liveByte s s.machine a = Quic.DerIntGet.RISCV64.fetchBytes[i]! ∧ s.footprint (s.physicalAt a).toNat
  wrapperFetch : ∀ m, CallFrame s m → ∀ j ∈ offsetsRISCV64,
    InitialFetchGranules (view s m) m (address l.actualEntry j) (halfword j) (halfword (j+2))
  integerFetch : ∀ m, CallFrame s m → ∀ j ∈ Quic.DerIntGet.RISCV64.sites,
    InitialFetchGranules (view s m) m (address (integerActual l) j)
      (Quic.DerIntGet.RISCV64.halfword j) (Quic.DerIntGet.RISCV64.halfword (j+2))
  boundsProtected : ∀ i < 24, s.footprint (s.physicalAt (address (key l s).bounds i)).toNat
  boundsRead : ∀ m, CallFrame s m → ∀ i < 3,
    let a := address (key l s).bounds (8 * i)
    MappedRead s m a 8
  inputProtected : ∀ i < s.extents.input, s.footprint (s.physicalAt (address (key l s).input i)).toNat
  inputRead : ∀ m, CallFrame s m → ∀ i < s.extents.input,
    let a := address (key l s).input i
    MappedRead s m a 1
  signatureWrite : ∀ m, CallFrame s m → ∀ i < s.extents.signature,
    let a := address (key l s).signature i
    OrdinaryByteWrite m a (s.physicalAt a)
  foundWrite : ∀ m, CallFrame s m → 8 ≤ s.extents.found →
    OrdinaryWordWrite m (key l s).found (s.physicalAt (key l s).found)
  stackWrite : ∀ m, CallFrame s m → ∀ i < 10,
    let a := address ((key l s).sp - 80) (8 * i)
    OrdinaryWordWrite m a (s.physicalAt a)
  stackRead : ∀ m, CallFrame s m → ∀ i < 10,
    let a := address ((key l s).sp - 80) (8 * i)
    MappedRead s m a 8
  physicalWord : ∀ a, a = (key l s).found ∨
    (∃ i, i < 10 ∧ a = address ((key l s).sp - 80) (8 * i)) →
    ∀ i < 8, s.physicalAt (address a i) = address (s.physicalAt a) i
  writableUnprotected : ∀ a, Writable (key l s) s.extents a → ¬ s.footprint (s.physicalAt a).toNat
  writableNoSynonym : ∀ a, Writable (key l s) s.extents a → ∀ b, s.physicalAt a = s.physicalAt b → a = b

def Frame (s t : Invocation) : Prop :=
  ResidentFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def calleeGuest (l : Load .linuxRV) (s : Invocation) (m : RAMMachine) :
    Quic.DerIntGet.RISCV64.Guest :=
  ⟨m, ⟨s.extents.input, 8, 32⟩, s.mapping, s.physicalAt,
    fun physical => s.footprint physical ∨ ∃ i < 32,
      physical = (s.physicalAt (address ((key l s).sp - 80) i)).toNat⟩

def WrapperRun (l : Load .linuxRV) (es : List Access) (s t : RAMMachine) : Prop :=
  Executes es s t ∧ ∀ e ∈ es, (region l.actualEntry imageRISCV64.length).Contains e.pc

def IntegerRun (l : Load .linuxRV) (g : Invocation) (site : Nat) (es : List Access)
    (s t : RAMMachine) : Prop :=
  ∃ inner : Load .linuxRV, Nested l inner site ∧
    Quic.DerIntGet.RISCV64.Loaded inner (calleeGuest l g s) ∧
    Quic.DerIntGet.RISCV64.registered.run inner (calleeGuest l g s) es (calleeGuest l g t)

def MappedCalls (l : Load .linuxRV) (s : Invocation) (es : List Access) (t : Invocation) : Prop :=
  WrapperRun l es s.machine t.machine ∨
  (∃ a b c start finish, es = a ++ b ++ c ∧
    WrapperRun l a s.machine start ∧ IntegerRun l s 124 b start finish ∧ WrapperRun l c finish t.machine) ∨
  (∃ a b c d e firstStart firstEnd secondStart secondEnd, es = a ++ b ++ c ++ d ++ e ∧
    WrapperRun l a s.machine firstStart ∧ IntegerRun l s 124 b firstStart firstEnd ∧
    WrapperRun l c firstEnd secondStart ∧ IntegerRun l s 160 d secondStart secondEnd ∧
    WrapperRun l e secondEnd t.machine)

def registered : Model .linuxRV where
  State := Invocation
  image := imageRISCV64
  integerImage := Quic.DerIntGet.RISCV64.image
  entry := Loaded
  key := key
  run := fun l s es t => t = {s with machine := t.machine} ∧
    Executes es s.machine t.machine ∧ t.machine.regs.get? .PC = some (callReturn l) ∧
    (∀ e ∈ es, e.pc ≠ callReturn l)
  byte := fun s => liveByte s s.machine
  word := word
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (callReturn l) ∧
    t.machine.regs.get? .nextPC = some (callReturn l) ∧ Frame s t
  permissions := Frame
  mappedCalls := MappedCalls
  ordinary := fun p => offsetsRISCV64.map (address p.entry) ++
    Quic.DerIntGet.RISCV64.sites.map (address p.integerEntry)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.DerSigGet.RISCV64
