import Expected.QuicOnCRPublic

namespace Quic.OnCR.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile LoadPreserved)

structure Machine (p : Profile) (A S : Type) where
  cpu : Engine S
  initial : A → S
  buffers : A → Buffers
  loaded : Load p → A → Prop
  memory : A → S → Bytes
  status : S → Address
  abi : A → S → Prop
  input : ∀ a, Resources (buffers a) (memory a (initial a))

variable {p : Profile} {A S : Type} (m : Machine p A S)

def startBytes (a : A) := m.memory a (m.initial a)
def body (a : A) := (m.buffers a).body (startBytes m a)
def result (a : A) (t : S) := readLE (m.memory a t) (m.buffers a).output.toNat 8

def Returned (a : A) (t : S) := First m.cpu p (m.buffers a) (m.initial a) t
def Checked (a : A) (t : S) (es : List Event) :=
  Path m.cpu p (m.buffers a) es (m.initial a) t ∧ ∀ e ∈ es, permitted p (m.buffers a) e

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def budget : Nat := (5000 * 4080 + 16) * 20 + 9

def Covers := Across m fun a t => ∃ es, Checked m a t es ∧ es.length ≤ budget

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def Public (a d : A) :=
  m.buffers a = m.buffers d ∧ SameWire (m.buffers a)
    (view (startBytes m a) (m.buffers a).packet) (view (startBytes m d) (m.buffers d).packet)

def ObservationAgrees {α : Type} (project : List Event → α) :=
  ∀ l a t l' d u, m.loaded l a → m.loaded l' d → Returned m a t → Returned m d u →
    Public m a d → ∃ es fs, Checked m a t es ∧ Checked m d u fs ∧ project es = project fs

def Status (_ : A) (t : S) := m.status t = 0

structure Report (a : A) (t : S) : Prop where
  status : Status m a t
  published : result m a t = reference (body m a)

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < 8, m.memory a t ((m.buffers a).output.toNat+i) =
    startBytes m a ((m.buffers a).output.toNat+i)

def Independent := ∀ l a t l' d u, m.loaded l a → m.loaded l' d →
  Returned m a t → Returned m d u → body m a = body m d →
    m.status t = m.status u ∧ result m a t = result m d u

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a)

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
    timing := ∀ charge : Event → Nat, ObservationAgrees m (fun es => (es.map charge).sum)
    interaction := Covers m ∧ Across m (Report m) ∧ Rollback m } with
    calleePreconditions := Covers m
    resourceOwnership := Across m (Report m) ∧ Preserved m ∧ Covers m }

end Quic.OnCR.Registered
