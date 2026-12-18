import Expected.QuicCertExtsExecution

namespace Quic.CertExts.Registered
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
  input : A → Input

def Public {p : Profile} {A S : Type} (m : Machine p A S) (a d : A) :=
  m.buffers a = m.buffers d ∧ m.input a = m.input d

variable {p : Profile} {A S : Type} (m : Machine p A S)

def startBytes (a : A) := m.memory a (m.initial a)

def Returned (a : A) (t : S) :=
  First m.cpu p (m.buffers a) (m.children a) (m.initial a) t

def Checked (a : A) (t : S) (es : List Observation) :=
  Route m.cpu p (m.buffers a) (m.children a) es (m.initial a) t

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def budget : Nat := 10000000

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ budget

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    Public m a a' →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def Status (_ : A) (t : S) := m.status t = 0

def outputWord (a : A) (t : S) (i : Nat) :=
  BitVec.ofNat 64 (readLE (m.memory a t) ((m.buffers a).output.toNat + i) 8)

structure Report (a : A) (t : S) : Prop where
  status : Status m a t
  found : outputWord m a t 0 = (outcome (m.input a)).2.1
  start : outputWord m a t 8 = (outcome (m.input a)).2.2.1
  stop : outputWord m a t 16 = (outcome (m.input a)).2.2.2

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ v, ¬ ((m.buffers a).scratch p).Contains v →
    m.memory a t v.toNat = startBytes m a v.toNat

def Independent := ∀ l a t l' d u, m.loaded l a → m.loaded l' d →
  Returned m a t → Returned m d u → m.input a = m.input d →
  m.status t = m.status u ∧ outputWord m a t 0 = outputWord m d u 0 ∧
  outputWord m a t 8 = outputWord m d u 8 ∧ outputWord m a t 16 = outputWord m d u 16

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  Source (m.buffers a) (startBytes m a) (m.input a)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
    image := fetchImage p
    loading := LoadPreserved p
    status := Across m (Status m)
    capacity := Across m (Status m)
    output := Across m (Report m)
    independence := Independent m
    rollback := Rollback m
    commits := Across m (Report m) ∧ Rollback m
    footprint := Entry m ∧ Preserved m ∧ Covers m
    abi := Across m m.abi
    execution := Terminates m ∧ Covers m
    trace := ObservationAgrees m id
    disclosure := Across m (Report m) ∧ Preserved m
    timing := ∀ charge : Observation → Nat, ObservationAgrees m (fun es => (es.map charge).sum)
    interaction := Covers m ∧ Across m (Report m) ∧ Rollback m } with
    calleePreconditions := Covers m
    resourceOwnership := Across m (Report m) ∧ Preserved m ∧ Covers m }

end Quic.CertExts.Registered
