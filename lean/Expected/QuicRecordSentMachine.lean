import Expected.QuicRecordSentEntry

namespace Quic.RecordSent.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile LoadPreserved)

/-- Recovery state and send geometry are public. The packet number and
    frame contents are not needed to predict the observed trace. -/
structure Public (x y : Input) : Prop where
  conn : x.conn = y.conn
  record : x.record = y.record
  count : x.count = y.count
  flight : x.inFlight = y.inFlight
  eliciting : x.eliciting = y.eliciting
  space : x.eliciting → x.base = y.base
  timer : x.eliciting → x.timer = y.timer

def fuel (x : Input) := 640 + 7 * x.refBytes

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
  status : m.status t = 0
  state : ∀ j < (m.input a).extent, arena m a t j = (m.input a).after j

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = m.memory a (m.initial a) v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' → m.input a = m.input a' →
    m.status t = m.status t' ∧
    (∀ i < (m.input a).extent, arena m a t i = arena m a' t' i)

def Reserved := Across m fun a _ =>
  let x := m.input a
  x.used + 1 ≤ x.capacity ∧ x.ring ≤ x.record ∧ x.record + 128 ≤ x.extent ∧
    x.refBytes ≤ 96 ∧ x.info < 2^40

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Agrees (m.buffers a) (m.memory a (m.initial a)) (m.input a)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m fun a t => m.status t = 0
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
    resourceOwnership := Across m (Result m) ∧ Preserved m ∧ Reserved m
    noDoubleRelease := Reserved m }

end Quic.RecordSent.Registered
