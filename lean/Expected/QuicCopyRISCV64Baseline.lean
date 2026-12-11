import Expected.QuicCopyBaseline
import Expected.QuicCopyRISCV64Loop

noncomputable section
namespace Quic.Copy.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Copy.Registered
open Quic.Put24.Contract (Load)

structure Input where
  call : EntryInput
  map : LinuxMapping
  physicalAt : Address → Address
  stack : Address

structure Output where
  state : RAMMachine
  physicalAt : Address → Address

def view (state : RAMMachine) (physicalAt : Address → Address) : ByteMemory :=
  fun a => (state.mem[(physicalAt a).toNat]?).getD 0

def key (load : Load .linuxRV) (s : Input) : Public :=
  ⟨s.call.entry, s.call.dst, s.call.src, s.call.countPointer, s.stack, continuation load,
    (s.call.remaining s.map).toNat⟩

structure Loaded (load : Load .linuxRV) (s : Input) : Prop where
  identity : load.linkedEntry = linkedEntry .linuxRV
  actual : s.call.entry = load.actualEntry
  geometry : EntryGeometry .linuxRV (key load s)
  ready : EntryReady s.call s.map
  stackRegister : s.call.state.regs.get? .x2 = some s.stack
  stackAligned : s.stack.toNat % 16 = 0
  targetEven : Sail.BitVec.access (continuation load) 0 = 0#1
  loan : LoopGrants s.map s.physicalAt (s.call.start s.map s.physicalAt) s.call.eight (continuation load)
  placement : DestinationPlacement s.call s.map s.physicalAt
  sourceView : ∀ i, i < (s.call.remaining s.map).toNat →
    view s.call.state s.physicalAt (address s.call.src i) = s.map.byteAt (address s.call.src i)
  noAlias : ∀ a, ¬ Inside s.call.dst (s.call.remaining s.map).toNat a →
    ∀ i, i < (s.call.remaining s.map).toNat →
      (s.physicalAt a).toNat ≠ (destinationAt s.call.dst s.physicalAt i).toNat

def widthGuard (p : Public) : Bool := ((p.dst ||| p.src) &&& 7) == 0

def publicEntryEvents (p : Public) : List Event :=
  [⟨p.entry, some (p.countPointer, 8), none⟩, ⟨p.entry + 2, none, none⟩,
    ⟨p.entry + 6, none, none⟩, ⟨p.entry + 8, none, none⟩] ++
    if widthGuard p then [⟨p.entry + 10, none, none⟩] else []

def registeredAccess (e : Event) : Registered.Access := ⟨e.pc, e.read, e.write⟩

def traceAt (p : Public) : List Registered.Access :=
  (publicEntryEvents p ++ loopEvents p.entry p.src p.dst p.count (widthGuard p)).map registeredAccess

def ordinary (base : Address) : List Address := sites.map (address base)

def registered : Model .linuxRV where
  Initial := Input
  Final := Output
  image := (imageBytes.take bodyLength).map UInt8.ofBitVec
  entry := Loaded
  key := key
  run := fun l s events t =>
    events = traceAt (key l s) ∧ t.physicalAt = s.physicalAt ∧
    ObservedReplay s.call.state (callEvents s.call s.map) t.state
  trace := traceAt
  before := fun s => view s.call.state s.physicalAt
  after := fun t => view t.state t.physicalAt
  status := fun t => (t.state.regs.get? .x10).getD 1
  abi := fun l _ t => t.state.regs.get? .PC = some (continuation l)
  frame := fun _ s t => RegistersPreserved s.call.state t.state
  bound := fun n => 7 * n + 9
  ordinary := ordinary

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements registered)

end Quic.Copy.RISCV64
