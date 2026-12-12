import Expected.QuicPut24Contract
import Reference.QuicHeapAlloc

namespace Quic.HeapAlloc.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)

structure Buffers where
  entry : Address
  state : Address
  requested : Address
  payload : Address
  stack : Address
  continuation : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.requestRegion (p : Buffers) : Region := ⟨p.requested, 8⟩
def Buffers.payloadRegion (p : Buffers) : Region := ⟨p.payload, 8⟩

def inside (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

structure Leases (p : Buffers) (text stackBytes : Nat) : Prop where
  valid : ∀ r ∈ [p.stateRegion, p.requestRegion, p.payloadRegion,
    ⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩], r.Valid
  aligned : ∀ a ∈ [p.state, p.requested, p.payload], a.toNat % 8 = 0
  stateApart : ∀ r ∈ [p.requestRegion, p.payloadRegion, ⟨p.entry, text⟩,
    ⟨p.stack, stackBytes⟩], p.stateRegion.Disjoint r
  payloadApart : ∀ r ∈ [p.requestRegion, ⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩],
    p.payloadRegion.Disjoint r
  returnOutside : ¬ (Region.mk p.entry text).Contains p.continuation

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.state.toNat + a)
def requestWord (mem : Bytes) (p : Buffers) : Nat := readLE mem p.requested.toNat 8

def expected (mem : Bytes) (p : Buffers) : Result :=
  result (stateBytes mem p) (requestWord mem p)

def outputBytes (mem : Bytes) (p : Buffers) : Bytes :=
  let r := expected mem p
  fun a => if p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8 then
    (EthLib.Base.ByteOrder.toLE 8 r.payload).getD (a - p.payload.toNat) 0
  else if p.state.toNat ≤ a ∧ a < p.state.toNat + p.extent then
    r.after (stateBytes mem p) (a - p.state.toNat)
  else mem a

/-- Control data covers the advertised pointers, request, heap geometry,
heads and the selected list successor. The used count and payload bytes
do not participate in control flow. -/
structure Public where
  pointers : Buffers
  request : Nat
  heapStart : Nat
  heapSize : Nat
  heads : List Nat
  selectedNext : Option Nat
  deriving DecidableEq

def publicKey (mem : Bytes) (p : Buffers) : Public :=
  let state := stateBytes mem p
  let request := requestWord mem p
  let start := readLE state heapOffsetField 8
  let size := readLE state heapSizeField 8
  let heads := orders.map (fun k => readLE state (headField k) 8)
  let next := (select state size request).map (fun (_, _, offset) =>
    readLE state (start + offset + 8) 8)
  ⟨p, request, start, size, heads, next⟩

inductive Access where
  | read | write
  deriving DecidableEq

structure Event where
  pc : Address
  width : Nat
  data : Option (Access × Address × Nat) := none
  deriving DecidableEq

def permitted (p : Buffers) (text stackBytes : Nat) (e : Event) : Prop :=
  inside ⟨p.entry, text⟩ e.pc e.width ∧
  match e.data with
  | none => True
  | some (.read, a, w) =>
    inside p.stateRegion a w ∨ inside p.requestRegion a w ∨ inside ⟨p.stack, stackBytes⟩ a w
  | some (.write, a, w) => inside p.stateRegion a w ∨ inside p.payloadRegion a w

def changed (p : Buffers) (r : Result) (a : Nat) : Prop :=
  (p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8) ∨
  ∃ w ∈ r.writes, p.state.toNat + w.offset ≤ a ∧ a < p.state.toNat + w.offset + w.width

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
  statusWord : Final → BitVec 64
  returned : Load profile → Initial → Final → Prop
  externalActions : Load profile → List Event → List ExternalAction

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → List Event → m.Final → Prop) : Prop :=
  ∀ load s events t, m.entry load s → m.run load s events t → P load s events t

def ByteResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t => m.after t = outputBytes (m.before s) (m.buffers load s)

def NoRoom {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t =>
    let p := m.buffers load s
    (expected (m.before s) p).payload = 0 →
      ∀ a, p.state.toNat ≤ a → a < p.state.toNat + p.extent → m.after t a = m.before s a

def Rollback {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ s _ t => m.statusWord t ≠ 0 → m.after t = m.before s

def Frame {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t =>
    ∀ a, ¬ changed (m.buffers load s) (expected (m.before s) (m.buffers load s)) a →
      m.after t a = m.before s a

def Observation {profile : Profile} (m : Model profile) {α : Type}
    (project : List Event → α) : Prop :=
  ∀ load load' s s' es es' t t', m.entry load s → m.entry load' s' →
    m.run load s es t → m.run load' s' es' t' →
    publicKey (m.before s) (m.buffers load s) = publicKey (m.before s') (m.buffers load' s') →
    project es = project es'

def Trace {profile : Profile} (m : Model profile) : Prop := Observation m id

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Executions m fun _ _ _ t => m.statusWord t = 0
    capacity := NoRoom m
    output := ByteResult m
    independence := Executions m fun load s _ t =>
      let p := m.buffers load s
      ∀ j < 8, m.after t (p.payload.toNat + j) =
        (EthLib.Base.ByteOrder.toLE 8 (expected (m.before s) p).payload).getD j 0
    rollback := Rollback m
    commits := NoRoom m ∧ ByteResult m
    footprint := Frame m ∧ Executions m (fun load s events _ =>
      ∀ e ∈ events, permitted (m.buffers load s) m.image.length m.stackBytes e)
    abi := Executions m fun load s _ t => m.returned load s t
    execution :=
      (∀ load s, m.entry load s → ∃ events t, m.run load s events t) ∧
      Executions m (fun _ _ events _ => events.length ≤ 1400)
    trace := Trace m
    disclosure := ByteResult m ∧ Frame m
    timing := ∀ (cost : Event → Nat) (retire : Nat),
      Observation m (fun es => es.length * retire + (es.map cost).sum)
    interaction := Executions m fun load _ events _ => m.externalActions load events = [] }

end Quic.HeapAlloc.Registered
