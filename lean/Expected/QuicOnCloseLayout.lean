import Expected.QuicOnCloseImages
import Expected.QuicLookupBaseline
import Expected.QuicConnCloseContract
import Reference.QuicOnClose

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds)
open Quic.Slot.Registered (Inputs)
variable {p : Profile}

def ownSize : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 48
  | _ => 32

def closeDepth (p : Profile) := 48 + p.stack

/-- The connection table, code placement and nested stack loans are fixed
    before the handler runs. The child CPU, its stack contents and all of
    its argument registers have to be constructed from the handler steps. -/
structure Data (p : Profile) where
  d : Lookup.Data p .connection
  l : Load p
  entry : Address
  ret : Address
  event : Address
  eventSize : Nat
  fields : Address → Fields
  now : Address
  error : Address
  close : ConnClose.Linked.Load (Linked.profile p)
  installation : close.build = .combined
  closeBranch : close.incoming = Linked.closeSite p
  closeSlide : close.slide = l.slide
  pc : l.actualEntry = entry
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 (Linked.source p).pc
  resume : ret = atByte l.actualCall p.callLength
  slide : d.l.slide = l.slide
  nested : d.l.linkedCall = Linked.childPC p
  site : d.e = Linked.edge p
  handle : d.b.handle = event + 16
  room : 32 ≤ eventSize
  size : eventSize = 32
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
def conn := c.d.b.state + c.d.v.answer
def clock := c.d.b.state + 208
def codeWord := c.event + 24
def flagAddr := c.d.b.state + c.d.v.answer + 72
def flags (off : Address) := (c.fields off).flags
def selected := c.fields c.d.v.answer
def targetSlot : Region := ⟨c.conn,2520⟩
def active := c.d.v.answer ≠ 0 ∧ c.selected.state.toNat < 3
def closeStack : Region := ⟨c.base - BitVec.ofNat 64 (closeDepth p),closeDepth p⟩
def depth : Region := ⟨c.closeStack.base,closeDepth p + ownSize p⟩
def changed : Region := ⟨c.flagAddr,8⟩
def updateAt (a : Address) := c.d.v.answer ≠ 0 ∧ c.changed.Contains a
def writable (a : Address) := c.frame.Contains a ∨ c.updateAt a
def touched (a : Address) := c.frame.Contains a ∨
    (c.active ∧ (c.closeStack.Contains a ∨ c.targetSlot.Contains a))
def texts := [c.code,c.incoming,c.d.b.code p .connection,c.d.b.callee p]

def adjusted (header : Address → Slot.Header) : Lookup.Data p .connection :=
  {c.d with v := {c.d.v with header := header}}

end Data

structure Loans (c : Data p) : Prop where
  depth : c.depth.Valid
  enough : closeDepth p ≤ c.base.toNat
  deepData : c.depth.Disjoint c.input ∧ c.depth.Disjoint c.d.b.ram
  deepCode : ∀ r ∈ c.texts, c.depth.Disjoint r
  deepRead : ∀ a, c.closeStack.Contains a → c.d.w.readable a ∧ c.d.w.ordinary a ∧ c.d.w.exclusive a
  deepConcurrent : ∀ pair ∈ c.d.w.concurrent, pair.1.Disjoint c.depth
  event : c.input.Valid
  aligned : c.event.toNat % 8 = 0
  eventState : c.input.Disjoint c.d.b.ram
  stack : c.d.b.low.toNat + c.stack.size < 2^64
  out : c.d.b.output = atByte c.base (if p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm then 16 else 0)
  data : c.stack.Disjoint c.input ∧ c.stack.Disjoint c.d.b.ram
  text : ∀ r ∈ c.texts, r.Valid ∧ c.stack.Disjoint r ∧ c.input.Disjoint r ∧ c.d.b.ram.Disjoint r ∧
    ∀ a, r.Contains a → c.d.w.executable a
  separate : c.code.Disjoint (c.d.b.code p .connection) ∧ c.code.Disjoint (c.d.b.callee p)
  closePC : ¬ c.code.Contains c.close.base ∧ ¬ (c.d.b.code p .connection).Contains c.close.base ∧
    ¬ (c.d.b.callee p).Contains c.close.base ∧ c.close.base ≠ c.ret
  ret : ¬ c.code.Contains c.ret ∧ ¬ (c.d.b.code p .connection).Contains c.ret ∧
    ¬ (c.d.b.callee p).Contains c.ret
  read : ∀ r ∈ [c.input,c.stack,c.d.b.ram], ∀ a, r.Contains a → c.d.w.readable a ∧ c.d.w.ordinary a
  exclusive : ∀ r ∈ [c.frame,c.d.b.ram], ∀ a, r.Contains a → c.d.w.exclusive a
  concurrent : ∀ pair ∈ c.d.w.concurrent, pair.1.Disjoint c.stack ∧ pair.1.Disjoint c.d.b.ram ∧
    (pair.2 = true → pair.1.Disjoint c.input ∧ ∀ r ∈ c.texts, pair.1.Disjoint r)

structure Loaded (c : Data p) (m : Address → BitVec 8) : Prop where
  source : Holds m c.incoming.base (Linked.source p).window
  code : Holds m c.entry (Linked.text p)
  child : Holds m c.d.b.entry (Lookup.Linked.text p .connection)
  slot : Holds m c.d.b.target (Slot.Registered.image p)

def Nested {p} (child : Lookup.Model p .connection) (c : Data p) (es : List Slot.Registered.Obs) :=
  ∃ s t, Lookup.Public c.d (child.data s) ∧ c.d.l = (child.data s).l ∧
    Lookup.Witness child s t es

def project (read : Address → Address) (conn : Address) : Fields :=
  ⟨read (conn+8),read (conn+72),read (conn+88),read (conn+0x8e0),read (conn+0x8e8),read (conn+0x830)⟩

def Projection (c : Data p) (read : Address → Address) :=
  c.now = read c.clock ∧ c.error = read c.codeWord ∧
    (c.d.v.answer ≠ 0 → c.selected = project read c.conn)

def Reference (c : Data p) :=
  update c.d.v.table c.d.v.count c.d.v.handle c.d.v.header c.fields c.error c.now

def changes (c : Data p) : List (Address × Address) :=
  match Reference c with
  | none => []
  | some (slot,transition) => ConnClose.connectionWrites (c.d.b.state+slot) (some transition)

def Exact (c : Data p) (read : Address → Option (BitVec 8)) :=
  ∀ (a v : Address), (a,v) ∈ changes c →
    ∀ i, i < 8 → read (atByte a i) = some ((v >>> (8 * i)).setWidth 8)

end Quic.OnClose
