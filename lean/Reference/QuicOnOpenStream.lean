import Reference.QuicStreamNew
import Reference.QuicAssignIDs
import Reference.QuicAction
import Reference.QuicSlot

namespace Quic.OnOpenStream

open Quic.HeapAlloc

/-- asm-quic 5639375176492a3d80d595a2db6eadf0836dcb3e, docs/reference/streams.md,
    docs/reference/node.md and include/state.inc. The opening history is supplied
    only for a matching active connection. RFC 9000 §§2.1 and 4.6 use ETHLIB's
    stream limit validity rule through AssignIDs.Valid. -/
structure Input where
  connections : Nat
  streams : Nat
  extent : Nat
  heap : Nat
  event : Bytes
  arena : Bytes
  history : AssignIDs.Input
  capacity : Nat
  count : Nat
  actions : Bytes

namespace Input

def handle (x : Input) := BitVec.ofNat 64 (readLE x.event 16 8)
def tag (x : Input) := readLE x.event 24 8
def layout (x : Input) : StreamNew.Layout :=
  ⟨x.connections, x.streams, Slot.index x.handle⟩
def members (x : Input) := x.history.newestFirst.map AssignIDs.Stream.slot
def header (x : Input) (off : BitVec 64) : Slot.Header :=
  ⟨BitVec.ofNat 32 (readLE x.arena off.toNat 4),
    BitVec.ofNat 32 (readLE x.arena (off.toNat + 4) 4)⟩
def offset (x : Input) :=
  Slot.result 1480 (BitVec.ofNat 64 x.connections) 2520 x.handle x.header
def Active (x : Input) : Prop :=
  x.offset ≠ 0 ∧ readLE x.arena (x.offset.toNat + 8) 8 = 2
instance (x : Input) : Decidable x.Active := by unfold Active; infer_instance

def opened (x : Input) : Option Nat :=
  if x.Active then (StreamNew.selected x.layout x.arena).map (· / StreamAt.stride)
  else none

def request (x : Input) : StreamNew.Request := ⟨x.offset.toNat, noBlock, x.tag⟩

def allocated (x : Input) (i : Nat) : Bytes :=
  (StreamNew.fields x.layout x.arena x.request i).foldl (fun b w => w.apply b)
    (StreamNew.reserve x.layout x.arena i)

def pending (x : Input) (i : Nat) : AssignIDs.Input :=
  { x.history with newestFirst := ⟨i, none⟩ :: x.history.newestFirst }

def assigned (x : Input) (i : Nat) := AssignIDs.reference (x.pending i)

def notification (x : Input) := Action.append x.capacity x.count ⟨6, 40⟩

def status (x : Input) : BitVec 64 :=
  if x.opened.isSome then 0 else Action.status x.notification

def Sufficient (x : Input) : Prop := x.opened.isSome ∨ 24 + x.count + 40 ≤ x.capacity

/-- The zero stream handle left by Action.append signals rejection. Copy the
    connection handle and tag verbatim into the last 16 bytes. -/
def notified (x : Input) (j : Nat) : UInt8 :=
  match x.notification with
  | none => x.actions j
  | some c =>
    if c.offset + 24 ≤ j ∧ j < c.offset + 40 then x.event (16 + (j - (c.offset + 24)))
    else UInt8.ofBitVec (Action.stateByte (fun k => (x.actions k).toBitVec) (some c) j)

def actionsAfter (x : Input) := if x.opened.isSome then x.actions else x.notified

/-- All offsets are relative to the arena. This word-level description
    fixes every byte, including the unchanged bytes between updated words. -/
structure Assigned (x : Input) (i : Nat) (after : Bytes) : Prop where
  count : readLE after (x.layout.base.conn + 2152) 8 = (x.assigned i).opened
  ids : ∀ a ∈ (x.assigned i).assignments,
    readLE after (x.layout.base.slot a.slot + 32) 8 = a.id
  frame : ∀ j < x.extent,
    ((x.assigned i).assignments = [] ∨ j < x.layout.base.conn + 2152 ∨
      x.layout.base.conn + 2160 ≤ j) →
    (∀ a ∈ (x.assigned i).assignments,
      j < x.layout.base.slot a.slot + 32 ∨ x.layout.base.slot a.slot + 40 ≤ j) →
    after j = x.allocated i j

def ArenaAfter (x : Input) (after : Bytes) : Prop :=
  match x.opened with
  | some i => x.Assigned i after
  | none => ∀ j < x.extent, after j = x.arena j

end Input

end Quic.OnOpenStream
