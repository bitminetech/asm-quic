import Expected.QuicPeerStreamDisclosure

namespace Quic.PeerStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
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
  input : ∀ a, Resources (buffers a) (memory a (initial a))

variable {p : Profile} {A S : Type} (m : Machine p A S)

def startBytes (a : A) := m.memory a (m.initial a)

def Returned (a : A) (t : S) :=
  First m.cpu p (m.buffers a) (m.children a) (m.initial a) t

def Checked (a : A) (t : S) (es : List Observation) :=
  Route m.cpu p (m.buffers a) (m.children a) es (m.initial a) t

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ loopBudget (m.input a).layout 0 + 9*(m.input a).layout.count + 192

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    Public (m.input a) (m.input a') →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def arena (a : A) (t : S) := view (m.memory a t) (m.buffers a).state

def Status (a : A) (t : S) := m.status t = 0

def outputWord (a : A) (t : S) (i : Nat) :=
  BitVec.ofNat 64 (readLE (m.memory a t) ((m.buffers a).output.toNat + i) 8)

def ValidDirectory {b : Buffers} {x : Bytes} (r : Resources b x) (y : Bytes) :=
  ∃ added : List Nat, StreamFree.Header r.layout.base y ∧
    (added ++ r.members).Nodup ∧
    StreamFree.Links r.layout.base y r.layout.base.root (added ++ r.members) ∧
    readLE y (r.layout.base.conn + 2160) 8 =
      readLE (view x b.state) (r.layout.base.conn + 2160) 8 + added.length ∧
    readLE y (r.layout.base.conn + 2160) 8 ≤ readLE (view x b.state) (r.layout.base.conn + 2168) 8 ∧
    added.length + r.members.length ≤ r.layout.count

structure Result (a : A) (t : S) : Prop where
  status : Status m a t
  state : ∀ j < (m.buffers a).extent, arena m a t j = (expected (m.input a)).arena j
  error : outputWord m a t 0 = BitVec.ofNat 64 (expected (m.input a)).error
  offset : outputWord m a t 8 = BitVec.ofNat 64 (expected (m.input a)).offset
  directory : ValidDirectory (m.input a) (arena m a t)

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

structure SameInput (b d : Buffers) (x y : Bytes) : Prop where
  extent : b.extent = d.extent
  state : ∀ i < b.extent, view x b.state i = view y d.state i
  request : ∀ i < 16, view x b.request i = view y d.request i

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' →
    SameInput (m.buffers a) (m.buffers a') (startBytes m a) (startBytes m a') →
    m.status t = m.status t' ∧ (∀ j < (m.buffers a).extent, arena m a t j = arena m a' t' j) ∧
    outputWord m a t 0 = outputWord m a' t' 0 ∧ outputWord m a t 8 = outputWord m a' t' 8

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  (m.input a).layout.base.table < (m.buffers a).extent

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

end Quic.PeerStream.Registered
