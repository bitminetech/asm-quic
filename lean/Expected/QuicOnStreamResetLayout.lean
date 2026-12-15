import Expected.QuicOnStreamResetImages
import Expected.QuicLookupBaseline
import Expected.QuicStreamResetLocalModel
import Reference.QuicOnStreamReset

namespace Quic.OnStreamReset
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds)
open Quic.Slot.Registered (Inputs)
variable {p : Profile}

namespace Reset
export Quic.StreamResetLocal.Registered (Buffers Links Geometry Public Input arena errorOf
  streamOf publicKey untouched images inScope)
end Reset

def ownSize : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 48
  | _ => 32

/-- The stream table, code placement and nested stack loans are fixed
    before the handler runs. The child CPU, its stack contents and all of
    its argument registers have to be constructed from the handler steps. -/
structure Data (p : Profile) where
  d : Lookup.Data p .stream
  l : Load p
  entry : Address
  ret : Address
  event : Address
  eventSize : Nat
  reset : Load p
  drop : Load p
  heap : Load p
  resetOrigin : reset.linkedEntry = (Linked.cleanup p).dest
  resetCall : reset.linkedCall = Linked.resetPC p
  resetSlide : reset.slide = l.slide
  pc : l.actualEntry = entry
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 (Linked.source p).pc
  resume : ret = atByte l.actualCall p.callLength
  slide : d.l.slide = l.slide
  nested : d.l.linkedCall = Linked.childPC p
  site : d.e = Linked.edge p
  handle : d.b.handle = event + 16
  room : 32 ≤ eventSize
  multiple : eventSize % 8 = 0

namespace Data
variable (c : Data p)
def code : Region := ⟨c.entry,(Linked.text p).length⟩
def incoming : Region :=
  ⟨c.l.actualCall - BitVec.ofNat 64 (Linked.source p).prefixBytes.length,(Linked.source p).window.length⟩
def input : Region := ⟨c.event,c.eventSize⟩
def base := atByte c.d.b.low (c.d.b.stack p).size
def own : Region := ⟨c.base,ownSize p⟩
def stack : Region := ⟨c.d.b.low,(c.d.b.stack p).size + ownSize p⟩
def frame : Region := ⟨c.d.b.low,(c.d.b.stack p).size + (ownSize p - p.stack)⟩
def sp := atByte c.base (ownSize p - p.stack)
def buffers : Reset.Buffers :=
  ⟨c.reset.actualEntry,c.drop.actualEntry,c.heap.actualEntry,c.d.b.state,c.d.b.output,c.event+24,
    c.base - BitVec.ofNat 64 p.stack,atByte c.reset.actualCall p.callLength,c.d.b.size⟩
def writable (a : Address) := c.frame.Contains a ∨ ¬ Reset.untouched p c.buffers a
def areas := [c.buffers.stackWrite,(c.buffers.drop p).stackWrite p,(c.buffers.receiver p).stackWrite p]
def resetTexts := c.buffers.code p :: Reset.images p c.buffers
def texts := [c.code,c.incoming,c.d.b.code p .stream,c.d.b.callee p]

def adjusted (header : Address → Slot.Header) : Lookup.Data p .stream :=
  {c.d with v := {c.d.v with header := header}}

end Data

structure Loans (c : Data p) : Prop where
  event : c.input.Valid
  aligned : c.event.toNat % 8 = 0
  eventState : c.input.Disjoint c.d.b.ram
  stack : c.d.b.low.toNat + c.stack.size < 2^64
  out : c.d.b.output = atByte c.base (if p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm then 16 else 0)
  data : c.stack.Disjoint c.input ∧ c.stack.Disjoint c.d.b.ram
  text : ∀ r ∈ c.texts, r.Valid ∧ c.stack.Disjoint r ∧ c.input.Disjoint r ∧ c.d.b.ram.Disjoint r ∧
    ∀ a, r.Contains a → c.d.w.executable a
  separate : c.code.Disjoint (c.d.b.code p .stream) ∧ c.code.Disjoint (c.d.b.callee p)
  ret : ¬ c.code.Contains c.ret ∧ ¬ (c.d.b.code p .stream).Contains c.ret ∧
    ¬ (c.d.b.callee p).Contains c.ret
  destination : ¬ c.code.Contains c.reset.actualEntry ∧
    ¬ (c.d.b.code p .stream).Contains c.reset.actualEntry ∧
    ¬ (c.d.b.callee p).Contains c.reset.actualEntry
  links : Reset.Links c.reset c.drop c.heap c.buffers
  geometry : Reset.Geometry p c.buffers
  regions : ∀ r ∈ c.resetTexts, r.Valid ∧ c.stack.Disjoint r ∧ c.input.Disjoint r ∧
    (∀ t ∈ c.texts, r.Disjoint t) ∧ ¬ r.Contains c.ret ∧ ∀ a, r.Contains a → c.d.w.executable a
  borrowed : ∀ r ∈ c.areas, r.Valid ∧ r.Disjoint c.input ∧ r.Disjoint c.own ∧
    (∀ t ∈ c.texts, r.Disjoint t) ∧
    (∀ a, r.Contains a → c.d.w.readable a ∧ c.d.w.ordinary a ∧ c.d.w.exclusive a) ∧
    ∀ pair ∈ c.d.w.concurrent, pair.1.Disjoint r
  textProtected : ∀ pair ∈ c.d.w.concurrent, pair.2 = true → ∀ r ∈ c.resetTexts, pair.1.Disjoint r
  read : ∀ r ∈ [c.input,c.stack,c.d.b.ram], ∀ a, r.Contains a → c.d.w.readable a ∧ c.d.w.ordinary a
  exclusive : ∀ r ∈ [c.frame,c.d.b.ram], ∀ a, r.Contains a → c.d.w.exclusive a
  concurrent : ∀ pair ∈ c.d.w.concurrent, pair.1.Disjoint c.stack ∧ pair.1.Disjoint c.d.b.ram ∧
    (pair.2 = true → pair.1.Disjoint c.input ∧ ∀ r ∈ c.texts, pair.1.Disjoint r)

structure Loaded (c : Data p) (m : Address → BitVec 8) : Prop where
  source : Holds m c.incoming.base (Linked.source p).window
  code : Holds m c.entry (Linked.text p)
  child : Holds m c.d.b.entry (Lookup.Linked.text p .stream)
  slot : Holds m c.d.b.target (Slot.Registered.image p)

open Quic.HeapAlloc (Bytes Heap readLE)

structure Resources (c : Data p) (mem : Bytes) where
  tx : List Nat
  rx : List Nat
  heap : c.d.v.answer ≠ 0 → Heap (Reset.arena mem c.buffers) c.d.b.size
  slot : ∀ h, StreamDrop.StreamSlot (heap h) c.d.v.answer.toNat
  send : ∀ h, StreamDrop.Chain (heap h) c.d.v.answer.toNat tx
  pending : ∀ h, StreamDropRx.Chain (heap h) c.d.v.answer.toNat rx
  exclusive : (tx ++ rx).Nodup

def key {c : Data p} {mem : Bytes} (r : Resources c mem) (h : c.d.v.answer ≠ 0) : Reset.Public :=
  let arena := Reset.arena mem c.buffers
  let off := c.d.v.answer.toNat
  let heap := r.heap h
  ⟨c.buffers,off,r.tx,r.rx,StreamResetLocal.already arena off,
    (StreamResetLocal.flags arena off).getLsbD 8,heap.start,heap.top,
    (· ∈ heap.blocks),heap.freeList⟩

def Exact {c : Data p} {mem : Bytes} (r : Resources c mem) (after : Bytes) : Prop :=
  let m := Reset.arena mem c.buffers
  let actual := Reset.arena after c.buffers
  let code := Reset.errorOf mem c.buffers
  (∃ final, Result c.d.v.table c.d.v.count c.d.v.handle c.d.v.header c.d.b.size code m r.tx r.rx final ∧
    ∀ i < c.d.b.size, actual i = final i) ∧
  ∀ h, StreamResetLocal.Outcome (r.heap h) c.d.v.answer.toNat code r.tx r.rx actual

end Quic.OnStreamReset
