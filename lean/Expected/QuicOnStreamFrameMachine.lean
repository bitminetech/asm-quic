import Expected.QuicOnStreamFrameOwned
import Expected.QuicPeerStreamMachine

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Load Profile LoadPreserved)

structure Public {b d : Buffers} {x y : Bytes} {r : Resources b x} {q : Resources d y}
    (p : Profile) (o : Owned r) (j : Owned q) : Prop where
  buffers : b = d
  directory : PeerStream.Registered.Public r.peer q.peer
  span : r.size = q.size
  done : (resolved r).offset ≠ 0 →
    StreamDrop.receiveDone (resolved r).arena (resolved r).offset =
      StreamDrop.receiveDone (resolved q).arena (resolved q).offset
  limits : checkSize (resolved r) →
    credit (resolved r).arena r.peer.layout.base.conn (resolved r).offset =
      credit (resolved q).arena q.peer.layout.base.conn (resolved q).offset ∧ r.size = q.size
  clip : accepted (resolved r) r.peer.layout.base.conn r.size →
    (segmentInput o).request = (segmentInput j).request
  queues : r.size.stop < StreamRead.streamLimit →
    accepted (resolved r) r.peer.layout.base.conn r.size →
    (segmentInput o).request.start < (segmentInput o).request.stop →
    o.rx = j.rx ∧ (∀ i ∈ o.rx,
      SegmentAdd.left (segmentInput o).arena i = SegmentAdd.left (segmentInput j).arena i ∧
      SegmentAdd.lengthAt (segmentInput o).arena i = SegmentAdd.lengthAt (segmentInput j).arena i) ∧
      SegmentAdd.HeapMatch o.heap j.heap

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

def budget (a : A) := PeerStream.Registered.loopBudget (m.input a).peer.layout 0 +
  9*(m.input a).peer.layout.count + 512 +
    SegmentAdd.Registered.fuel (segmentInput (m.owned a))

def Covers :=
  Across m fun a t => ∃ es, Checked m a t es ∧ cost es ≤ budget m a

def Terminates := ∀ l a, m.loaded l a → ∃ t, Returned m a t

def ObservationAgrees {α : Type} (project : List Observation → α) :=
  ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' → Returned m a t → Returned m a' t' →
    Public p (m.owned a) (m.owned a') →
    ∃ es fs, Checked m a t es ∧ Checked m a' t' fs ∧ project es = project fs

def arena (a : A) (t : S) := view (m.memory a t) (m.buffers a).state

def Status (a : A) (t : S) := m.status t = 0

def outputWord (a : A) (t : S) (i : Nat) :=
  BitVec.ofNat 64 (readLE (m.memory a t) ((m.buffers a).output.toNat + i) 8)

structure Report (a : A) (t : S) : Prop where
  status : Status m a t
  state : Outcome (m.owned a) (arena m a t)
  error : outputWord m a t 0 = BitVec.ofNat 64 (expected (m.owned a)).error
  offset : outputWord m a t 8 = BitVec.ofNat 64 (expected (m.owned a)).offset

def Preserved := Across m fun a t => ∀ v, untouched p (m.buffers a) v →
  m.memory a t v.toNat = startBytes m a v.toNat

def Rollback := Across m fun a t => m.status t ≠ 0 →
  ∀ i < (m.buffers a).extent, arena m a t i = arena m a (m.initial a) i

structure SameInput (b d : Buffers) (x y : Bytes) : Prop where
  extent : b.extent = d.extent
  state : ∀ i < b.extent, view x b.state i = view y d.state i
  dataSize : b.dataSize = d.dataSize
  data : ∀ i < b.dataSize, view x b.data i = view y d.data i
  request : ∀ i < 48, view x b.request i = view y d.request i

def Independent := ∀ l a t l' a' t', m.loaded l a → m.loaded l' a' →
    Returned m a t → Returned m a' t' →
    SameInput (m.buffers a) (m.buffers a') (startBytes m a) (startBytes m a') →
    m.status t = m.status t' ∧ (∀ j < (m.buffers a).extent, arena m a t j = arena m a' t' j) ∧
    outputWord m a t 0 = outputWord m a' t' 0 ∧ outputWord m a t 8 = outputWord m a' t' 8

def Entry := ∀ l a, m.loaded l a → Geometry p (m.buffers a) ∧
  (m.input a).peer.layout.base.table < (m.buffers a).extent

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

end Quic.OnStreamFrame.Registered
