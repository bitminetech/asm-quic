import Expected.QuicDiscardSpaceOutcome
import Expected.QuicDiscardSpaceCost
import Expected.QuicDiscardSpacePublic

namespace Quic.DiscardSpace.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load LoadPreserved)

/-- The raw return relation has no checked contracts in its premises.
    A separate history witnesses all instruction and callee obligations. -/
structure Model (pr : Profile) where
  Initial : Type
  State : Type
  Log : Type
  Deployment : Load pr → Initial → Type
  buffers : Initial → Buffers
  before : Initial → Bytes
  after : Initial → State → Bytes
  input : ∀ a, Input (before a) (buffers a)
  entry : ∀ l a, Deployment l a → Prop
  run : ∀ l a, Deployment l a → State → Prop
  checked : ∀ l a, Deployment l a → Log → State → Prop
  count : Log → Nat
  status : State → Option Address
  abi : Initial → State → Prop
  callees : Prop

variable {pr : Profile} (m : Model pr)

def Every (P : ∀ l a, m.Deployment l a → m.State → Prop) :=
  ∀ l a z t, m.entry l a z → m.run l a z t → P l a z t

def Results := Every m fun _ a _ t =>
  let p := m.buffers a
  Outcome (m.input a) (requestBytes (m.before a) p) (stateBytes (m.after a t) p)

def Protected := Every m fun _ a _ t =>
  ∀ v : Address, untouched pr (m.buffers a) v →
    m.after a t v.toNat = m.before a v.toNat

def Preserved := Every m fun _ a _ t =>
  ∀ i < 16, m.after a t ((m.buffers a).request.toNat+i) = m.before a ((m.buffers a).request.toNat+i)

def Rollback := Every m fun _ a _ t =>
  m.status t ≠ some 0 → ∀ i < (m.buffers a).extent,
    stateBytes (m.after a t) (m.buffers a) i = stateBytes (m.before a) (m.buffers a) i

/-- A checked history consists solely of scoped RAM instructions and registered
    core calls. The bound includes the space lookup, sent-record retirement, both releases and timer recomputation. -/
def InBounds := Every m fun l a z t =>
  Geometry pr (m.buffers a) ∧ ∃ log, m.checked l a z log t ∧
    m.count log ≤ budget pr (stateBytes (m.before a) (m.buffers a)) (requestBytes (m.before a) (m.buffers a))

def Terminates := ∀ l a z, m.entry l a z → ∃ t, m.run l a z t ∧ ∀ u, m.run l a z u → t = u

def Observation {α : Type} (project : m.Log → α) :=
  ∀ l a z t l' b z' u, m.entry l a z → m.run l a z t → m.entry l' b z' → m.run l' b z' u →
    Agrees (m.input a) (m.input b) →
    ∃ h j, m.checked l a z h t ∧ m.checked l' b z' j u ∧ project h = project j

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage pr
      loading := LoadPreserved pr
      status := Every m fun _ a _ t => m.status t = some DiscardSpace.status
      capacity := Results m
      output := Results m
      independence := Preserved m ∧ Results m
      rollback := Rollback m
      commits := Results m
      footprint := Protected m ∧ InBounds m
      abi := Every m fun _ a _ t => m.abi a t
      execution := Terminates m ∧ InBounds m
      trace := Observation m id
      disclosure := Results m ∧ Protected m ∧ Observation m id
      timing := ∀ cost : m.Log → Nat, Observation m cost
      interaction := InBounds m
    } with
    calleePreconditions := m.callees ∧ InBounds m
    resourceOwnership := Results m ∧ Protected m
    noDoubleRelease := Results m }

end Quic.DiscardSpace.Registered
