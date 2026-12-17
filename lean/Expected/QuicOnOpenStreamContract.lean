import Expected.QuicOnOpenStreamLinked
import Expected.QuicStreamNewContract
import Expected.QuicLookupBaseline
import Expected.QuicAssignIDsBaseline
import Expected.QuicActionImages
import Requirements.QuicOnOpenStream

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  conn : Load p
  slot : Load p
  create : Load p
  nested : StreamNew.Registered.Calls p
  assign : Load p
  action : Load p

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  conn : Child l c.conn (linkMap p).connEntry (linkMap p).conn
  slotEntry : c.slot.linkedEntry = Slot.Registered.linkedEntry p
  slotSite : c.slot.linkedCall = Lookup.Linked.childPC p .connection
  slotSlide : c.slot.slide = c.conn.slide
  create : Child l c.create (linkMap p).newEntry (linkMap p).create
  nested : StreamNew.Registered.Resolved c.create c.nested
  assign : Child l c.assign (linkMap p).assignEntry (linkMap p).assign
  action : Child l c.action (linkMap p).actionEntry (linkMap p).action

inductive Callee where
  | conn | create | assign | action
  deriving DecidableEq

structure Buffers where
  entry : Address
  lookup : Address
  slot : Address
  create : Address
  alloc : Address
  connIndex : Address
  streamIndex : Address
  assign : Address
  action : Address
  event : Address
  state : Address
  actions : Address
  sp : Address
  ret : Address
  extent : Nat
  capacity : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 144
  | .linuxRV => 160
  | _ => 88

def actionImage : Profile → List UInt8
  | .linuxArm | .windowsArm | .macosArm => Action.Registered.imageArm
  -- The aligned fetch at offset 64 includes the two bytes after the final C.RET.
  | .linuxRV => Action.Registered.imageRV ++ [0x01, 0x00]
  | _ => Action.Registered.imageX86

def writable (p : Profile) := frame p + p.stack + StreamNew.Registered.stackWritable p

namespace Buffers

variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.event, 32⟩
def arena : Region := ⟨b.state, b.extent⟩
def list : Region := ⟨b.actions, b.capacity⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def request := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 64
  | .linuxRV => 80
  | _ => 8)
def locator := if p = .linuxRV then b.fp p + 112 else b.request p
def appendArg := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 32)
def output := b.appendArg p + 16

def child : Callee → Address
  | .conn => b.lookup
  | .create => b.create
  | .assign => b.assign
  | .action => b.action

def newBuffers : StreamNew.Registered.Buffers :=
  ⟨b.create, b.alloc, b.connIndex, b.streamIndex, b.state, b.request p,
    b.childSP p, b.entry + BitVec.ofNat 64 (match p with
      | .linuxArm | .windowsArm | .macosArm => 100
      | .linuxRV => 76
      | _ => 89), b.extent⟩

def connBuffers : Lookup.Buffers :=
  ⟨b.lookup, b.slot, b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 48
    | .linuxRV => 40
    | _ => 33), b.state, b.event + 16, b.request p,
    b.childSP p - BitVec.ofNat 64 (Lookup.owned p), b.extent⟩

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def images : List Region :=
  [b.code p, (b.connBuffers p).code p .connection, (b.connBuffers p).callee p,
    ⟨b.assign, AssignIDs.fetchExtent p⟩, ⟨b.action, (actionImage p).length⟩] ++
  (b.newBuffers p).images p

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  eventAlign : b.event.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  actionAlign : b.actions.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.arena :: b.list :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.list :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.list :: b.stack p :: b.images p, ¬ r.Contains b.ret

def callerBinding {p : Profile} (l : Load p) (b : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  l.linkedEntry = (linkMap p).entry ∧
  ∃ edge ∈ (linkMap p).incoming,
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := l.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    l.linkedCall = edge.site ∧ edge.setup.length ≤ l.actualCall.toNat ∧ r.Valid ∧
    b.arena.Disjoint r ∧ b.list.Disjoint r ∧ (b.stack p).Disjoint r ∧
    exec base text.length ∧ readsImage read base text

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

structure Agrees (b : Buffers) (mem : Bytes) (x : Input) : Prop where
  valid : Valid x
  extent : b.extent = x.extent
  capacity : b.capacity = x.capacity
  state : ∀ i < b.extent, view mem b.state i = x.arena i
  event : ∀ i < 32, view mem b.event i = x.event i
  actions : ∀ i < b.capacity, view mem b.actions i = x.actions i

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.list a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ b.list.Contains v ∧ ¬ (b.scratch p).Contains v

def lookupValues (x : Input) : Slot.Registered.Inputs :=
  ⟨1480, BitVec.ofNat 64 x.connections, 2520, x.handle, x.header⟩

def flags (x : Input) := x.history.newestFirst.map fun s => (s.slot, s.id.isNone)

structure Public (x y : Input) : Prop where
  lookup : Slot.Registered.Agrees (lookupValues x) (lookupValues y)
  offset : x.offset = y.offset
  active : x.Active ↔ y.Active
  layout : x.layout = y.layout
  heap : x.heap = y.heap
  selected : x.Active → StreamNew.selected x.layout x.arena = StreamNew.selected y.layout y.arena
  server : x.opened.isSome → x.history.server = y.history.server
  limit : x.opened.isSome → x.history.peerLimit.val = y.history.peerLimit.val
  opened : x.opened.isSome → x.history.opened = y.history.opened
  order : x.opened.isSome → flags x = flags y
  count : x.opened.isNone → x.count = y.count

end Quic.OnOpenStream.Registered
