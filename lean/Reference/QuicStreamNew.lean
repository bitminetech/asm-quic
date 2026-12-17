import Reference.QuicAllocSlot
import Reference.QuicStreamFree
import Reference.QuicConnIndex

namespace Quic.StreamNew

open Quic.HeapAlloc

/-- asm-quic 523fc7938eb95016e3023a3a7d65bb86b9f9ace9,
    include/state.inc and docs/reference/streams.md. The request carries
    a state offset followed by the initial ID and application tag. -/
structure Request where
  ownerOffset : Nat
  id : Nat
  tag : Nat

def decode (r : Bytes) : Request := ⟨readLE r 0 8, readLE r 8 8, readLE r 16 8⟩

def Request.pending (r : Request) : Bool := r.id == noBlock

structure Layout where
  connections : Nat
  count : Nat
  owner : Nat

def Layout.base (l : Layout) : StreamFree.Layout :=
  ⟨l.connections, l.count, l.owner, 0, [], []⟩

/-- Only the table projections are needed. In particular we do not
    require the allocator to know the TLS, heap or packet contents. -/
structure Input (l : Layout) (n : Nat) (m r : Bytes) (xs : List Nat) : Prop where
  bounds : StreamFree.Bounds l.base n
  header : StreamFree.Header l.base m
  connection : (decode r).ownerOffset = l.base.conn
  unique : xs.Nodup
  links : StreamFree.Links l.base m l.base.root xs

def table (l : Layout) (m : Bytes) : Bytes := fun a => m (l.base.table + a)

def selected (l : Layout) (m : Bytes) :=
  AllocSlot.select (table l m) l.count StreamAt.stride

def enough (l : Layout) (m : Bytes) : Prop :=
  ∃ i < l.count, readLE m (l.base.slot i + 4) 4 = 0

def status (l : Layout) (m : Bytes) : BitVec 64 :=
  (AllocSlot.status (selected l m)).toBitVec

/-- Increment only the generation, set the used word and clear the rest
    of the chosen slot, even if a former owner left nonzero bytes. -/
def reserve (l : Layout) (m : Bytes) (i : Nat) : Bytes := fun a =>
  let s := l.base.slot i
  if s ≤ a ∧ a < s + StreamAt.stride then
    AllocSlot.liveHeader (readLE m s 4) (a - s)
  else m a

def credit (l : Layout) (m : Bytes) (r : Request) :=
  readLE m (l.base.conn + (if r.pending then 2072 else 2064)) 8

/-- RFC 9000 §3.2. The caller checks stream IDs and limits. This helper
    sets the directional credit, attaches the pending notification and
    publishes the new link only after populating its fields. -/
def fields (l : Layout) (m : Bytes) (r : Request) (i : Nat) : List Write :=
  let s := l.base.slot i
  [⟨s + 8, 8, l.owner⟩, ⟨s + 16, 8, readLE m l.base.conn 4⟩,
   ⟨s + 24, 8, readLE m l.base.root 8⟩, ⟨s + 32, 8, r.id⟩,
   ⟨s + 40, 8, r.tag⟩, ⟨s + 48, 8, if r.pending then 3 else 2⟩,
   ⟨s + 120, 8, credit l m r⟩, ⟨s + 328, 8, noBlock⟩,
   ⟨s + 336, 8, readLE m 128 8⟩, ⟨l.base.root, 8, i⟩]

def install (l : Layout) (m r : Bytes) (i : Nat) :=
  (fields l m (decode r) i).foldl (fun b w => w.apply b) (reserve l m i)

def result (l : Layout) (m r : Bytes) : Bytes :=
  match selected l m with
  | none => m
  | some d => install l m r (d / StreamAt.stride)

structure Created (l : Layout) (m out : Bytes) (xs : List Nat) (i : Nat) : Prop where
  first : i < l.count ∧ readLE m (l.base.slot i + 4) 4 = 0 ∧
    ∀ j < i, readLE m (l.base.slot j + 4) 4 ≠ 0
  header : StreamFree.Header l.base out
  unique : (i :: xs).Nodup
  links : StreamFree.Links l.base out l.base.root (i :: xs)
  generation : readLE out (l.base.slot i) 4 =
    (readLE m (l.base.slot i) 4 + 1) % 4294967296
  frame : ∀ a, (a < l.base.slot i ∨ l.base.slot i + StreamAt.stride ≤ a) →
    (a < l.base.root ∨ l.base.root + 8 ≤ a) → out a = m a

end Quic.StreamNew
