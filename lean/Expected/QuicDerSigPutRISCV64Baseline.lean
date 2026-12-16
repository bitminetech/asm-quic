import Models.RISCV64Resident
import Models.QuicDerSigPutRISCV64
import Expected.QuicDerIntPutRISCV64Baseline

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.DerIntPut (Access address region slice callReturn)
open Quic.DerIntPut.RISCV64 (Guest liveByte view word reg)
open Quic.Put24.Contract (Load)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def key (l : Load .linuxRV) (g : Guest) : Public :=
  let s := g.machine
  let src := reg s .x10
  ⟨l.actualEntry, nestedEntry l, src, reg s .x11, reg s .x12, reg s .x2, callReturn l,
    scalarControl (slice (liveByte g s) src 32),
    scalarControl (slice (liveByte g s) (address src 32) 32)⟩

/-- Only the two ABI book-keeping registers may differ from the guest's
protected non-scratch registers before the final return. -/
def CallFrame (s : Guest) (m : RAMMachine) : Prop :=
  ResidentFrame s.footprint (put (put s.machine .x1 (reg m .x1)) .x2 (reg m .x2)) m

def Writable (p : Public) (a : Address) : Prop :=
  p.destination.Contains a ∨ p.writtenWord.Contains a ∨ (p.stackWritable .linuxRV).Contains a

structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  linked : ∃ a b, Linked l a b
  geometry : Geometry .linuxRV (key l s) fetchBytes.length
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (callReturn l)
  registers : ∀ r ∈ [.x2, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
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
  continuationExecutable : ∀ j ∈ [18, 38], s.mapping.executable (address l.actualEntry j)
  wrapperCode : ∀ i < fetchBytes.length,
    let a := address l.actualEntry i
    liveByte s s.machine a = fetchBytes[i]! ∧ s.footprint (s.physicalAt a).toNat
  integerCode : ∀ i < Quic.DerIntPut.RISCV64.fetchBytes.length,
    let a := address (nestedEntry l) i
    liveByte s s.machine a = Quic.DerIntPut.RISCV64.fetchBytes[i]! ∧
      s.footprint (s.physicalAt a).toNat
  wrapperFetch : ∀ m, CallFrame s m → ∀ j ∈ offsetsRISCV64,
    InitialFetchGranules (view s m) m (address l.actualEntry j) (halfword j) (halfword (j + 2))
  integerFetch : ∀ m, CallFrame s m → ∀ j ∈ Quic.DerIntPut.RISCV64.sites,
    InitialFetchGranules (view s m) m (address (nestedEntry l) j)
      (Quic.DerIntPut.RISCV64.halfword j) (Quic.DerIntPut.RISCV64.halfword (j + 2))
  sourceProtected : ∀ i < 64, s.footprint (s.physicalAt (address (key l s).src i)).toNat
  sourceRead : ∀ m, CallFrame s m → ∀ i < 64,
    let a := address (key l s).src i
    OrdinaryRead (view s m) m a 1 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  destinationWrite : ∀ m, CallFrame s m → ∀ i < 72,
    let a := address (key l s).dst i
    OrdinaryByteWrite m a (s.physicalAt a)
  lengthWrite : ∀ m, CallFrame s m →
    OrdinaryWordWrite m (key l s).written (s.physicalAt (key l s).written)
  stackWrite : ∀ m, CallFrame s m → ∀ i < 6,
    let a := address ((key l s).stackBase .linuxRV) (8 * i)
    OrdinaryWordWrite m a (s.physicalAt a)
  stackRead : ∀ m, CallFrame s m → ∀ i < 6,
    let a := address ((key l s).stackBase .linuxRV) (8 * i)
    OrdinaryRead (view s m) m a 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  physicalWord : ∀ a, a = (key l s).written ∨
    (∃ i, i < 6 ∧ a = address ((key l s).stackBase .linuxRV) (8 * i)) →
    ∀ i < 8, s.physicalAt (address a i) = address (s.physicalAt a) i
  writableUnprotected : ∀ a, Writable (key l s) a → ¬ s.footprint (s.physicalAt a).toNat
  writableNoSynonym : ∀ a, Writable (key l s) a → ∀ b, s.physicalAt a = s.physicalAt b → a = b

def Frame (s t : Guest) : Prop :=
  ResidentFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def MappedCalls (l : Load .linuxRV) (s : Guest) (es : List Access) (t : Guest) : Prop :=
  ∃ a b startR endR startS endS first r second encodedS last,
    Linked l a b ∧
    es = first ++ r ++ second ++ encodedS ++ last ∧
    Executes first s.machine startR.machine ∧
    Quic.DerIntPut.RISCV64.Loaded a startR ∧
    Quic.DerIntPut.RISCV64.registered.run a startR r endR ∧
    Executes second endR.machine startS.machine ∧
    Quic.DerIntPut.RISCV64.Loaded b startS ∧
    Quic.DerIntPut.RISCV64.registered.run b startS encodedS endS ∧
    Executes last endS.machine t.machine ∧
    startR = {s with machine := startR.machine} ∧ startS = {s with machine := startS.machine}

def registered : Model .linuxRV where
  State := Guest
  image := fetchBytes.map UInt8.ofBitVec
  entry := Loaded
  key := key
  run := fun l s es t => t = {s with machine := t.machine} ∧
    Executes es s.machine t.machine ∧ t.machine.regs.get? .PC = some (callReturn l) ∧
    (∀ e ∈ es, e.pc ≠ callReturn l)
  before := fun s => liveByte s s.machine
  word := word
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (callReturn l) ∧
    t.machine.regs.get? .nextPC = some (callReturn l) ∧ Frame s t
  permissions := Frame
  exactTrace := traceRV
  mappedCalls := MappedCalls
  ordinary := fun p => offsetsRISCV64.map (address p.entry) ++
    Quic.DerIntPut.RISCV64.sites.map (address p.integerEntry)

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.DerSigPut.RISCV64
