import Expected.QuicFrameStreamOwned
import Expected.QuicPeerStreamMachine

namespace Quic.FrameStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Load Profile LoadPreserved)

/-- At most three public width selectors, and none after a short field.
Payload bytes and the packet suffix are not part of this disclosure. -/
def widths : Nat → List UInt8 → List Nat
  | 0, _ => []
  | _+1, [] => []
  | n+1, x::xs =>
    let w := 2^(x.toNat / 64)
    w :: widths n ((x::xs).drop w)

def selectors {b : Buffers} {m : Bytes} (r : Resources b m) :=
  widths (1 + r.q.kind / 4 % 2 + r.q.kind / 2 % 2) (wire r.q (view m b.packet))

structure Public {b d : Buffers} {x y : Bytes} {r : Resources b x} {q : Resources d y}
    (p : Profile) (o : Owned r) (j : Owned q) : Prop where
  buffers : b = d
  request : r.q = q.q
  tags : selectors r = selectors q
  header : decoded r = decoded q
  receiver : ∀ h m n, ∀ u : Staged o h m, ∀ v : Staged j h n,
    OnStreamFrame.Registered.Public p u.owned v.owned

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
  owned : ∀ a, Owned (input a)

variable {p : Profile} {A S : Type} (m : Machine p A S)

def startBytes (a : A) := m.memory a (m.initial a)

def Returned (a : A) (t : S) :=
  First m.cpu p (m.buffers a) (m.children a) (m.initial a) t

def Checked (a : A) (t : S) (es : List Observation) :=
  Route m.cpu p (m.buffers a) (m.children a) es (m.initial a) t

def Across (post : A → S → Prop) :=
  ∀ l a t, m.loaded l a → Returned m a t → post a t

def budget (a : A) :=
  let l := (m.owned a).layout
  PeerStream.Registered.loopBudget l 0 + 9*l.count + 1024 +
    (1600 * (2 * (m.owned a).rx.length + 3) + 8 * (m.buffers a).capacity)

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ budget m a

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    Public p (m.owned a) (m.owned a') →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def arena (a : A) (t : S) := view (m.memory a t) (m.buffers a).state

def Status (a : A) (t : S) := m.status t = BitVec.ofNat 64 (expected (m.owned a)).status

def outputWord (a : A) (t : S) (i : Nat) :=
  BitVec.ofNat 64 (readLE (m.memory a t) ((m.buffers a).output.toNat + i) 8)

structure Report (a : A) (t : S) : Prop where
  status : Status m a t
  state : Outcome (m.owned a) (arena m a t)
  published : m.status t = 0 →
    outputWord m a t 0 = BitVec.ofNat 64 (expected (m.owned a)).error ∧
    outputWord m a t 8 = BitVec.ofNat 64 (expected (m.owned a)).next
  unchanged : m.status t ≠ 0 → Agree 16 (view (m.memory a t) (m.buffers a).output)
    (view (startBytes m a) (m.buffers a).output)

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

structure SameInput (b d : Buffers) (x y : Bytes) : Prop where
  extent : b.extent = d.extent
  state : ∀ i < b.extent, view x b.state i = view y d.state i
  capacity : b.capacity = d.capacity
  packet : Agree b.capacity (view x b.packet) (view y d.packet)
  request : Agree 32 (view x b.request) (view y d.request)

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' →
    SameInput (m.buffers a) (m.buffers a') (startBytes m a) (startBytes m a') →
    m.status t = m.status t' ∧ (∀ j < (m.buffers a).extent, arena m a t j = arena m a' t' j) ∧
    (m.status t = 0 → outputWord m a t 0 = outputWord m a' t' 0 ∧
      outputWord m a t 8 = outputWord m a' t' 8)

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
    timing := ∀ charge : Observation → Nat, ObservationAgrees m (fun es => (es.map charge).sum)
    interaction := Covers m ∧ Across m (Report m) ∧ Rollback m } with
    calleePreconditions := Covers m
    resourceOwnership := Across m (Report m) ∧ Preserved m ∧ Covers m }

end Quic.FrameStream.Registered
