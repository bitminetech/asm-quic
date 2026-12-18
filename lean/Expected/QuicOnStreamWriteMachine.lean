import Expected.QuicOnStreamWriteEntry

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile LoadPreserved)

/-- Only decisions that are reachable can disclose stream or allocator
    metadata. Event contents past the two header words and handle/length
    are deliberately absent, including every byte of the payload. -/
structure Public (x y : Input) : Prop where
  lookup : Slot.Registered.Agrees (lookupValues x) (lookupValues y)
  offset : x.offset = y.offset
  count : x.count = y.count
  send : x.offset ≠ 0 → x.flags.getLsbD 4 = y.flags.getLsbD 4
  reset : x.offset ≠ 0 → x.flags.getLsbD 11 = y.flags.getLsbD 11
  receive : x.offset ≠ 0 → x.flags.getLsbD 8 = y.flags.getLsbD 8
  written : x.offset ≠ 0 → x.written = y.written
  base : x.offset ≠ 0 → x.base = y.base
  limit : x.offset ≠ 0 → x.limit = y.limit
  tail : x.offset ≠ 0 → x.tail = y.tail
  tx : x.offset ≠ 0 → x.tx = y.tx
  rx : x.offset ≠ 0 → x.rx = y.rx
  heap : x.offset ≠ 0 → ∃ h : HeapAlloc.Heap x.arena x.extent, ∃ k : HeapAlloc.Heap y.arena y.extent,
    h.start = k.start ∧ h.top = k.top ∧ (∀ b, b ∈ h.blocks ↔ b ∈ k.blocks) ∧ h.freeList = k.freeList

def fuel (x : Input) :=
  1800 + 7 * x.count + 2424 * (x.tx.length + x.rx.length)

structure Machine (p : Profile) (A S : Type) where
  cpu : Engine S
  initial : A → S
  buffers : A → Buffers
  input : A → Input
  children : A → Children S
  loaded : Load p → A → Prop
  memory : A → S → Bytes
  status : S → Address
  abi : A → S → Prop

variable {p : Profile} {A S : Type} (m : Machine p A S)

def Returned (a : A) (t : S) :=
  First m.cpu p (m.buffers a) (m.children a) (m.initial a) t

def Checked (a : A) (t : S) (es : List Observation) :=
  Route m.cpu p (m.buffers a) (m.children a) es (m.initial a) t

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ fuel (m.input a)

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    m.buffers a = m.buffers a' → Public (m.input a) (m.input a') →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def arena (a : A) (t : S) := view (m.memory a t) (m.buffers a).state

structure Result (a : A) (t : S) : Prop where
  status : m.status t = OnStreamWrite.status
  state : ∃ out, (m.input a).Result out ∧ ∀ j < (m.input a).extent, arena m a t j = out j

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = m.memory a (m.initial a) v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' → m.input a = m.input a' →
    m.status t = m.status t' ∧
    (∀ i < (m.input a).extent, arena m a t i = arena m a' t' i)

def Distinct := Across m fun a _ => (m.input a).offset ≠ 0 →
  ((m.input a).tx ++ (m.input a).rx).Nodup

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Agrees (m.buffers a) (m.memory a (m.initial a)) (m.input a)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m fun a t => m.status t = OnStreamWrite.status
    capacity := Across m fun a t => m.status t = 0
    output := Across m (Result m)
    independence := Independent m
    rollback := Rollback m
    commits := Across m (Result m) ∧ Rollback m
    footprint := Entry m ∧ Preserved m ∧ Covers m
    abi := Across m m.abi
    execution := Terminates m ∧ Covers m
    trace := ObservationAgrees m id
    disclosure := Across m (Result m) ∧ Preserved m
    timing := ∀ charge : Observation → Nat, ObservationAgrees m (fun es => (es.map charge).sum)
    interaction := Covers m ∧ Across m (Result m) ∧ Rollback m } with
    calleePreconditions := Covers m
    resourceOwnership := Across m (Result m) ∧ Preserved m ∧ Distinct m
    noDoubleRelease := Distinct m }

end Quic.OnStreamWrite.Registered
