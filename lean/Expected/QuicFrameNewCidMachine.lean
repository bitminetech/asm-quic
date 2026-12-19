import Expected.QuicFrameNewCidPublic

namespace Quic.FrameNewCid.Registered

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
def expected (b : Buffers) (x : Bytes) :=
  reference (view x b.state) (view x b.packet) b.args

def Agree (s t : Bytes) (n : Nat) := ∀ i < n, s i = t i

def answer (b : Buffers) (x : Bytes) :=
  (readLE x b.output.toNat 8,readLE x (b.output.toNat+8) 8)

def reported (b : Buffers) (x y : Bytes) (code : Address) : Prop :=
  let result := expected b x
  code = BitVec.ofNat 64 result.status ∧ result.status ≠ 1 ∧
    Agree (view y b.state) result.arena b.extent ∧
    (code = 0 → answer b y = (result.error,result.next)) ∧
    (code ≠ 0 → Agree (view y b.state) (view x b.state) b.extent ∧
      Agree (view y b.output) (view x b.output) 16)

def Returned (a : A) (t : S) := First m.cpu p (m.buffers a) (m.initial a) t
def Checked (a : A) (t : S) (es : List Event) :=
  Path m.cpu p (m.buffers a) es (m.initial a) t ∧ ∀ e ∈ es, permitted p (m.buffers a) e

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def budget : Nat := 1024

def Covers := Across m fun a t => ∃ es, Checked m a t es ∧ es.length ≤ budget

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t


def Visible (a d : A) :=
  Public (m.buffers a) (m.buffers d) (startBytes m a) (startBytes m d)

def ObservationAgrees {α : Type} (project : List Event → α) :=
  ∀ l a t l' d u, m.loaded l a → m.loaded l' d → Returned m a t → Returned m d u →
    Visible m a d → ∃ es fs, Checked m a t es ∧ Checked m d u fs ∧ project es = project fs


def Status (a : A) (t : S) :=
  m.status t = BitVec.ofNat 64 (expected (m.buffers a) (startBytes m a)).status ∧
  (expected (m.buffers a) (startBytes m a)).status ≠ 1

def Report (a : A) (t : S) :=
  reported (m.buffers a) (startBytes m a) (m.memory a t) (m.status t)

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  let b := m.buffers a
  Agree (view (m.memory a t) b.state) (view (startBytes m a) b.state) b.extent ∧
    Agree (view (m.memory a t) b.output) (view (startBytes m a) b.output) 16

def SameInput (b d : Buffers) (x y : Bytes) : Prop :=
  b.args = d.args ∧ b.extent = d.extent ∧
    wire b.args (view x b.packet) = wire d.args (view y d.packet) ∧
    Agree (view x b.state) (view y d.state) b.extent

def Independent := ∀ l a t l' d u, m.loaded l a → m.loaded l' d →
  Returned m a t → Returned m d u →
    SameInput (m.buffers a) (m.buffers d) (startBytes m a) (startBytes m d) →
    m.status t = m.status u ∧
    Agree (view (m.memory a t) (m.buffers a).state)
      (view (m.memory d u) (m.buffers d).state) (m.buffers a).extent ∧
    (m.status t = 0 → answer (m.buffers a) (m.memory a t) = answer (m.buffers d) (m.memory d u))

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

end Quic.FrameNewCid.Registered
