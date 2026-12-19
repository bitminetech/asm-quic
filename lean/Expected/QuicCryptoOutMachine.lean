import Expected.QuicCryptoOutEntry

namespace Quic.CryptoOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile LoadPreserved)

def fuel (x : Input) :=
  1600 + 14 * x.request.count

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
  status : m.status t = BitVec.ofNat 64 (m.input a).answer.status
  state : ∀ j < (m.input a).size, arena m a t j = (m.input a).answer.state j

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = m.memory a (m.initial a) v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' → m.input a = m.input a' →
    m.status t = m.status t' ∧
    ∀ i < (m.input a).size, arena m a t i = arena m a' t' i

def Capacity := Across m fun a t =>
  let x := m.input a
  (m.status t = 1 ↔ TlsAppend.capacity < x.used + x.request.count ∨ room < x.queued + x.request.count) ∧
    (x.used + x.request.count ≤ TlsAppend.capacity → x.queued + x.request.count ≤ room →
      (x.payload ≠ 0 ∨ (HeapAlloc.result x.arena room).payload ≠ 0) → m.status t = 0)

/-- The connection retains all live blocks and the send slot and transcript
    are usable for the next call, including after a fresh allocation. -/
def Retains (x : Input) := ∀ v : Valid x,
  ∃ h : HeapAlloc.Heap x.answer.state x.size, h.start = v.heap.start ∧
    Layout h x.request ∧ ∀ b ∈ v.heap.blocks, b.free = false → b ∈ h.blocks

def NoRelease := Across m fun a t => Result m a t ∧ Retains (m.input a)

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Agrees (m.buffers a) (m.memory a (m.initial a)) (m.input a)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m fun a t => m.status t = BitVec.ofNat 64 (m.input a).answer.status
    capacity := Capacity m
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
    resourceOwnership := Across m (Result m) ∧ Preserved m ∧ NoRelease m
    noDoubleRelease := NoRelease m }

end Quic.CryptoOut.Registered
