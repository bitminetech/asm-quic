import Expected.QuicPut24Contract
import Reference.QuicHeapFree

namespace Quic.HeapFree.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)

structure Buffers where
  entry : Address
  state : Address
  offset : Address
  stack : Address
  continuation : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset, 8⟩

def inside (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

structure Leases (p : Buffers) (text stackBytes : Nat) : Prop where
  valid : ∀ r ∈ [p.stateRegion, p.offsetRegion,
    ⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩], r.Valid
  aligned : ∀ a ∈ [p.state, p.offset], a.toNat % 8 = 0
  stateApart : ∀ r ∈ [p.offsetRegion, ⟨p.entry, text⟩,
    ⟨p.stack, stackBytes⟩], p.stateRegion.Disjoint r
  offsetApart : ∀ r ∈ [⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩],
    p.offsetRegion.Disjoint r
  returnOutside : ¬ (Region.mk p.entry text).Contains p.continuation

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.state.toNat + a)
def offsetWord (mem : Bytes) (p : Buffers) : Nat := readLE mem p.offset.toNat 8

def validOffset (mem : Bytes) (p : Buffers) (heap : Heap (stateBytes mem p) p.extent) : Prop :=
  offsetWord mem p = 0 ∨ ∃ b, allocatedBlock heap (offsetWord mem p) = some b

def outputBytes (mem : Bytes) (p : Buffers) (heap : Heap (stateBytes mem p) p.extent) :
    Bytes := fun a =>
  if p.state.toNat ≤ a ∧ a < p.state.toNat + p.extent then
    after heap (offsetWord mem p) (a - p.state.toNat)
  else mem a

/-- Control data consists of public allocator topology and the caller's
    offset. The heap-used word and payload bytes are excluded. -/
structure Public where
  pointers : Buffers
  offset : Nat
  heapStart : Nat
  heapTop : Nat
  member : Block → Prop
  lists : Nat → List Nat

def publicKey (mem : Bytes) (p : Buffers) (heap : Heap (stateBytes mem p) p.extent) :
    Public := ⟨p, offsetWord mem p, heap.start, heap.top, (· ∈ heap.blocks), heap.freeList⟩

inductive Access where
  | read | write
  deriving DecidableEq

structure Event where
  pc : Address
  width : Nat
  data : List (Access × Address × Nat) := []
  deriving DecidableEq

def permitted (p : Buffers) (text stackBytes : Nat) (e : Event) : Prop :=
  inside ⟨p.entry, text⟩ e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, w) =>
    inside p.stateRegion a w ∨ inside p.offsetRegion a w ∨ inside ⟨p.stack, stackBytes⟩ a w
  | (.write, a, w) => inside p.stateRegion a w

def changed (mem : Bytes) (p : Buffers) (heap : Heap (stateBytes mem p) p.extent) (a : Nat) : Prop :=
  ∃ w ∈ writes heap (offsetWord mem p),
    p.state.toNat + w.offset ≤ a ∧ a < p.state.toNat + w.offset + w.width

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  image : List UInt8
  stackBytes : Nat
  entry : Load profile → Initial → Prop
  run : Load profile → Initial → List Event → Final → Prop
  buffers : Load profile → Initial → Buffers
  before : Initial → Bytes
  after : Final → Bytes
  heap : ∀ load s, Heap (stateBytes (before s) (buffers load s)) (buffers load s).extent
  statusWord : Final → BitVec 64
  returned : Load profile → Initial → Final → Prop
  externalActions : Load profile → List Event → List ExternalAction

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → List Event → m.Final → Prop) : Prop :=
  ∀ load s events t, m.entry load s → m.run load s events t → P load s events t

def ByteResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t => m.after t = outputBytes (m.before s) (m.buffers load s) (m.heap load s)

def NoOp {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t =>
    offsetWord (m.before s) (m.buffers load s) = 0 → m.after t = m.before s

def Rollback {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ s _ t => m.statusWord t ≠ 0 → m.after t = m.before s

def Frame {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t =>
    ∀ a, ¬ changed (m.before s) (m.buffers load s) (m.heap load s) a →
      m.after t a = m.before s a

def Observation {profile : Profile} (m : Model profile) {α : Type}
    (project : List Event → α) : Prop :=
  ∀ load load' s s' es es' t t', m.entry load s → m.entry load' s' →
    m.run load s es t → m.run load' s' es' t' →
    publicKey (m.before s) (m.buffers load s) (m.heap load s) =
      publicKey (m.before s') (m.buffers load' s') (m.heap load' s') →
    project es = project es'

def Trace {profile : Profile} (m : Model profile) : Prop := Observation m id

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Executions m fun _ _ _ t => m.statusWord t = 0
    capacity := Executions m fun load s _ _ =>
      ∀ w ∈ writes (m.heap load s) (offsetWord (m.before s) (m.buffers load s)),
        w.offset + w.width ≤ (m.buffers load s).extent
    output := ByteResult m
    independence := Executions m fun load s _ t =>
      let a := (m.buffers load s).offset.toNat
      ∀ j < 8, m.after t (a + j) = m.before s (a + j)
    rollback := Rollback m
    commits := NoOp m ∧ ByteResult m
    footprint := Frame m ∧ Executions m (fun load s events _ =>
      ∀ e ∈ events, permitted (m.buffers load s) m.image.length m.stackBytes e)
    abi := Executions m fun load s _ t => m.returned load s t
    execution :=
      (∀ load s, m.entry load s → ∃ events t, m.run load s events t) ∧
      Executions m (fun _ _ events _ => events.length ≤ 2400)
    trace := Trace m
    disclosure := ByteResult m ∧ Frame m
    timing := ∀ (cost : Event → Nat) (retire : Nat),
      Observation m (fun es => es.length * retire + (es.map cost).sum)
    interaction := Executions m fun load _ events _ => m.externalActions load events = [] }

end Quic.HeapFree.Registered
