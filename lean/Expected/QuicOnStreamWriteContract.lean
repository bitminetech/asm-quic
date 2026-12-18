import Expected.QuicOnStreamWriteLinked
import Expected.QuicStreamFreeContract
import Expected.QuicLookupBaseline
import Expected.QuicHeapAllocLinked
import Expected.QuicCopyBaseline
import Expected.QuicStreamResetLocalModel

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  lookup : Load p
  slot : Load p
  alloc : Load p
  copy : Load p
  reset : Load p
  drop : Load p
  release : Load p
  nested : StreamDrop.Registered.Links p

inductive Callee where
  | lookup | alloc | copy | reset
  deriving DecidableEq

structure Buffers where
  entry : Address
  lookup : Address
  slot : Address
  alloc : Address
  copy : Address
  reset : Address
  drop : Address
  release : Address
  event : Address
  state : Address
  sp : Address
  ret : Address
  extent : Nat
  eventSize : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 72

def allocatorSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 226
  | _ => 232

def writable (p : Profile) := frame p + p.stack + 16 +
  StreamDrop.Registered.stackWritable p + StreamDropRx.Registered.stackWritable p

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.event, b.eventSize⟩
def arena : Region := ⟨b.state, b.extent⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def locator := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 64
  | .linuxRV => 80
  | _ => 8)
def error := if p.stack = 8 then b.fp p else b.locator p + 8
def request := b.locator p + (if p.stack = 8 then 8 else 16)
def output := b.request p + 8

def child : Callee → Address
  | .lookup => b.lookup
  | .alloc => b.alloc
  | .copy => b.copy
  | .reset => b.reset

def lookupBuffers : Lookup.Buffers :=
  ⟨b.lookup, b.slot, b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 44
    | .linuxRV => 38
    | _ => 34), b.state, b.event + 16, b.locator p,
    b.childSP p - BitVec.ofNat 64 (Lookup.owned p), b.extent⟩

def allocBuffers : HeapAlloc.Registered.Buffers :=
  ⟨b.alloc, b.state, b.request p, b.output p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 148
    | .linuxRV => 124
    | _ => 159), b.extent⟩

def copyBuffers (x : Input) : Copy.Registered.Public :=
  ⟨b.copy, b.state + BitVec.ofNat 64 x.chunk + 16, b.event + 32,
    b.request p, b.childSP p, b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 192
    | .linuxRV => 158
    | _ => 215), x.count⟩

def resetBuffers : StreamResetLocal.Registered.Buffers :=
  ⟨b.reset, b.drop, b.release, b.state, b.locator p, b.error p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 264
    | .linuxRV => 216
    | _ => 277), b.extent⟩

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def allocCode : Region := ⟨b.alloc, allocatorSize p⟩
def copyCode : Region := ⟨b.copy, Copy.Registered.imageSize p + if p = .linuxRV then 2 else 0⟩
def images : List Region :=
  [b.code p, (b.lookupBuffers p).code p .stream, (b.lookupBuffers p).callee p,
    b.allocCode p, b.copyCode p, (b.resetBuffers p).code p] ++
  StreamResetLocal.Registered.images p (b.resetBuffers p)

end Buffers

structure Resolved {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  lookup : Child l c.lookup (linkMap p).lookupEntry (linkMap p).lookup
  slotEntry : c.slot.linkedEntry = Slot.Registered.linkedEntry p
  slotSite : c.slot.linkedCall = Lookup.Linked.childPC p .stream
  slotSlide : c.slot.slide = c.lookup.slide
  alloc : Child l c.alloc (linkMap p).allocEntry (linkMap p).alloc
  copy : Child l c.copy (linkMap p).copyEntry (linkMap p).copy
  reset : Child l c.reset (linkMap p).resetEntry (linkMap p).reset
  drop : StreamResetLocal.Registered.Links c.reset c.drop c.release (b.resetBuffers p)
  nested : StreamDrop.Registered.Resolved c.drop ((b.resetBuffers p).drop p) c.nested

structure Geometry (p : Profile) (b : Buffers) : Prop where
  eventAlign : b.event.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.arena :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.stack p :: b.images p, ¬ r.Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.arena a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.OnStreamWrite.Registered
