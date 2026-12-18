import Expected.QuicFrameCloseDisclosure

namespace Quic.FrameClose.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile LoadPreserved)

structure Machine (p : Profile) (A S : Type) where
  cpu : Engine S
  initial : A → S
  buffers : A → Buffers
  children : A → Children S
  loaded : Load p → A → Prop
  memory : A → S → Bytes
  status : S → Address
  abi : A → S → Prop

variable {p : Profile} {A S : Type} (m : Machine p A S)

def startBytes (a : A) := m.memory a (m.initial a)

def Returned (a : A) (t : S) :=
  First m.cpu p (m.buffers a) (m.children a) (m.initial a) t

def Checked (a : A) (t : S) (es : List Observation) :=
  Route m.cpu p (m.buffers a) (m.children a) es (m.initial a) t

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ 512

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    m.buffers a = m.buffers a' → Public p (m.buffers a) (startBytes m a) (startBytes m a') →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def arena (a : A) (t : S) := view (m.memory a t) (m.buffers a).state

def Status (a : A) (t : S) :=
  m.status t = (outcome (m.buffers a) (startBytes m a)).1

structure Result (a : A) (t : S) : Prop where
  status : Status m a t
  state : ∀ j < 2520, arena m a t j =
    view (after (m.buffers a) (startBytes m a)) (m.buffers a).state j

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < 2520, arena m a t i = arena m a (m.initial a) i

structure SameInput (b d : Buffers) (x y : Bytes) : Prop where
  kind : b.app = d.app
  packet : packetBytes b x = packetBytes d y
  clock : word x b.now = word y d.now
  state : ∀ j < 2520, view x b.state j = view y d.state j

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' →
    SameInput (m.buffers a) (m.buffers a') (startBytes m a) (startBytes m a') →
    m.status t = m.status t' ∧ (∀ j < 2520, arena m a t j = arena m a' t' j)

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Agrees (m.buffers a) (startBytes m a)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m (Status m)
    capacity := Across m (Status m)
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
    resourceOwnership := Across m (Result m) ∧ Preserved m ∧ Covers m }

end Quic.FrameClose.Registered
