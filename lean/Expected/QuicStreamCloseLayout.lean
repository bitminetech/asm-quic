import Expected.QuicStreamCloseImages
import Expected.QuicLookupBaseline
import Reference.QuicStreamClose

namespace Quic.StreamClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds)
open Quic.Slot.Registered (Inputs)
variable {p : Profile}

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
  flags : Address → Address
  pc : l.actualEntry = entry
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 (Linked.source p).pc
  resume : ret = atByte l.actualCall p.callLength
  slide : d.l.slide = l.slide
  nested : d.l.linkedCall = Linked.childPC p
  site : d.e = Linked.edge p
  handle : d.b.handle = event + 16
  room : 24 ≤ eventSize
  multiple : eventSize % 8 = 0

namespace Data
variable (c : Data p)
def code : Region := ⟨c.entry,(Linked.text p).length⟩
def incoming : Region :=
  ⟨c.l.actualCall - BitVec.ofNat 64 (Linked.source p).prefixBytes.length,(Linked.source p).window.length⟩
def input : Region := ⟨c.event,c.eventSize⟩
def base := atByte c.d.b.low (c.d.b.stack p).size
def own : Region := ⟨c.base,32⟩
def stack : Region := ⟨c.d.b.low,(c.d.b.stack p).size + 32⟩
def frame : Region := ⟨c.d.b.low,(c.d.b.stack p).size + (32 - p.stack)⟩
def sp := atByte c.base (32 - p.stack)
def flagAddr := c.d.b.state + c.d.v.answer + 48
def changed : Region := ⟨c.flagAddr,8⟩
def updateAt (a : Address) := c.d.v.answer ≠ 0 ∧ c.changed.Contains a
def writable (a : Address) := c.frame.Contains a ∨ c.updateAt a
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
  read : ∀ r ∈ [c.input,c.stack,c.d.b.ram], ∀ a, r.Contains a → c.d.w.readable a ∧ c.d.w.ordinary a
  exclusive : ∀ r ∈ [c.frame,c.d.b.ram], ∀ a, r.Contains a → c.d.w.exclusive a
  concurrent : ∀ pair ∈ c.d.w.concurrent, pair.1.Disjoint c.stack ∧ pair.1.Disjoint c.d.b.ram ∧
    (pair.2 = true → pair.1.Disjoint c.input ∧ ∀ r ∈ c.texts, pair.1.Disjoint r)

structure Loaded (c : Data p) (m : Address → BitVec 8) : Prop where
  source : Holds m c.incoming.base (Linked.source p).window
  code : Holds m c.entry (Linked.text p)
  child : Holds m c.d.b.entry (Lookup.Linked.text p .stream)
  slot : Holds m c.d.b.target (Slot.Registered.image p)

def Reference (c : Data p) :=
  update c.d.v.table c.d.v.count c.d.v.handle c.d.v.header c.flags

def Exact (c : Data p) (read : Address → Option (BitVec 8)) :=
  ∀ offset value, Reference c = some (offset,value) →
    ∀ i, i < 8 → read (atByte (c.d.b.state+offset) i) = some ((value >>> (8 * i)).setWidth 8)

end Quic.StreamClose
