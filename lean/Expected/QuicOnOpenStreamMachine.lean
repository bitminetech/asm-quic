import Expected.QuicOnOpenStreamExecution

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile LoadPreserved)

def fuel (x : Input) :=
  128 + StreamNew.Registered.fuel x.layout + AssignIDs.workBound x.streams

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
def actions (a : A) (t : S) := view (m.memory a t) (m.buffers a).actions

structure Result (a : A) (t : S) : Prop where
  status : m.status t = (m.input a).status
  state : (m.input a).ArenaAfter (arena m a t)
  list : ∀ i < (m.input a).capacity, actions m a t i = (m.input a).actionsAfter i

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = m.memory a (m.initial a) v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  (∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i) ∧
  (∀ i < (m.buffers a).capacity, actions m a t i = actions m a (m.initial a) i)

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' → m.input a = m.input a' →
    m.status t = m.status t' ∧
    (∀ i < (m.input a).extent, arena m a t i = arena m a' t' i) ∧
    (∀ i < (m.input a).capacity, actions m a t i = actions m a' t' i)

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Agrees (m.buffers a) (m.memory a (m.initial a)) (m.input a)

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m fun a t => m.status t = (m.input a).status
    capacity := Across m fun a t => (m.status t = 0 ↔ (m.input a).Sufficient)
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
    interaction := Covers m ∧ Across m (Result m) ∧ Rollback m }

end Quic.OnOpenStream.Registered
