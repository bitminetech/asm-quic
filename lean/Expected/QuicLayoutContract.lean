import Expected.QuicPut24Contract
import Reference.QuicLayout

namespace Quic.Layout.Registered

open Quic.Baseline Quic.Put24.Contract

def configOffsets : List Nat := [0, 8, 16, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 184]

structure Public where
  entry : Address
  configBase : Address
  extentBase : Address
  outputBase : Address
  stack : Address
  continuation : Address
  configExtent : Nat
  outputExtent : Nat
  configWords : List Nat
  deriving DecidableEq

def publicView (entry configBase extentBase outputBase stack continuation : Address)
    (extentBytes configBytes : Bytes) : Public :=
  let configExtent := readWord extentBytes 0
  let outputExtent := readWord extentBytes 8
  ⟨entry, configBase, extentBase, outputBase, stack, continuation, configExtent, outputExtent,
    if configPrefix ≤ configExtent ∧ resultSize ≤ outputExtent then
      configOffsets.map (readWord configBytes) else []⟩

structure Observation where
  pc : Address
  fetch : List Event
  reads : List Event
  writes : List Event
  deriving DecidableEq

def Footprint (p : Profile) (image : List UInt8) (k : Public) (trace : List Observation) : Prop :=
  ∀ o ∈ trace,
    (∀ e ∈ o.fetch, e.kind = .fetch ∧ Fits ⟨k.entry, image.length⟩ e) ∧
    (∀ e ∈ o.reads, e.kind = .read ∧
      (Fits ⟨k.configBase, min k.configExtent configPrefix⟩ e ∨
       Fits ⟨k.extentBase, 16⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e)) ∧
    (∀ e ∈ o.writes, e.kind = .write ∧ Fits ⟨k.outputBase, min k.outputExtent resultSize⟩ e)

def timed (timing : Timing) (env : timing.Environment) (trace : List Observation) : List Nat :=
  trace.flatMap fun o =>
    ((o.fetch ++ o.reads ++ o.writes).map (timing.cost env)) ++ [timing.retireCost env]

structure Machine (p : Profile) where
  State : Type
  image : List UInt8
  steps : Nat
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  configBytes : State → Bytes
  fetched : Load p → State → List Observation → State → Prop
  statusWord : State → Option Address
  read : State → Address → Option UInt8
  memoryFrame : State → State → Prop
  returned : Load p → State → State → Prop

def Machine.reference (m : Machine p) (load : Load p) (s : m.State) : Outcome :=
  let k := m.publicKey load s
  evaluate k.configExtent k.outputExtent (m.configBytes s)

def Machine.All (m : Machine p) (P : Load p → m.State → List Observation → m.State → Prop) :
    Prop :=
  ∀ load s trace t, m.admitted load s → m.fetched load s trace t → P load s trace t

def Machine.output (m : Machine p) (load : Load p) (s t : m.State)
    (outcome : Outcome) : Prop :=
  let k := m.publicKey load s
  let writes := match outcome with | .layout _ => resultSize | _ => 0
  (∀ a, (∀ i, i < writes → a ≠ k.outputBase + BitVec.ofNat 64 i) → m.read t a = m.read s a) ∧
    m.memoryFrame s t ∧
    match outcome with
    | .layout r => ∀ i, i < resultSize →
      m.read t (k.outputBase + BitVec.ofNat 64 i) = some (resultByte r i)
    | _ => True

def Machine.publicTrace (m : Machine p) : Prop :=
  ∀ load s t trace other final observations,
    m.admitted load s → m.admitted load other →
    m.publicKey load s = m.publicKey load other →
    m.fetched load s trace t → m.fetched load other observations final → trace = observations

def Machine.allowedReads (m : Machine p) (load : Load p) (s : m.State)
    (trace : List Observation) : Prop :=
  let k := m.publicKey load s
  ∀ o ∈ trace, ∀ e ∈ o.reads,
    (∃ i ∈ configOffsets, e.address = k.configBase + BitVec.ofNat 64 i ∧ e.width = 8) ∨
    (e.address = k.extentBase ∨ e.address = k.extentBase + 8) ∧ e.width = 8 ∨
    p.stack = 8 ∧ e.address = k.stack ∧ e.width = 8

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun load s _ t => m.statusWord t = some (BitVec.ofNat 64 (status (m.reference load s)))
    capacity := m.All fun load s _ t => m.statusWord t = some 1 ↔ (m.publicKey load s).outputExtent < resultSize
    output := m.All fun load s _ t => m.output load s t (m.reference load s)
    independence := m.publicTrace ∧ m.All fun load s trace _ => m.allowedReads load s trace
    rollback := m.All fun _ s _ t => m.statusWord t ≠ some 0 →
      (∀ a, m.read t a = m.read s a) ∧ m.memoryFrame s t
    commits := m.All fun load s _ t => m.output load s t (m.reference load s)
    footprint := m.All fun load s trace _ => Footprint p m.image (m.publicKey load s) trace
    abi := m.All fun load s _ t => m.returned load s t
    execution := (∀ load s, m.admitted load s → ∃ trace t, m.fetched load s trace t) ∧
      m.All fun _ _ trace _ => trace.length ≤ m.steps
    trace := m.publicTrace
    disclosure := m.All fun load s trace t => m.allowedReads load s trace ∧
      m.output load s t (m.reference load s) ∧
      m.statusWord t = some (BitVec.ofNat 64 (status (m.reference load s)))
    timing := ∀ timing env load s t trace other final observations,
      m.admitted load s → m.admitted load other →
      m.publicKey load s = m.publicKey load other →
      m.fetched load s trace t → m.fetched load other observations final →
      timed timing env trace = timed timing env observations
    interaction := m.All fun load s trace t =>
      m.allowedReads load s trace ∧ m.returned load s t }

end Quic.Layout.Registered
