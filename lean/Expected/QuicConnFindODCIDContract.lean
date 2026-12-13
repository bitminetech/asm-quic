import Expected.QuicConnFindODCIDTrace

namespace Quic.ConnFindODCID.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Event Timing LoadPreserved requirements)

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  publicView : Load p → State → Public
  inputExtents : State → Extents
  completed : Load p → State → Trace → State → Prop
  memory : State → Memory
  answer : State → Word × Option Word
  store : State → Word → Memory
  outputByte : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Word
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (claim : Load p → m.State → Trace → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.completed load s events t → claim load s events t

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  match (m.answer s).2 with
  | none => m.memory t = m.memory s
  | some value => m.memory t = m.store s value ∧
      ∀ i, i < 8 → m.outputByte s t i = some ((value >>> (8 * i)).setWidth 8)

def Machine.ResultsIndependent (m : Machine p) : Prop :=
  ∀ load s₁ s₂ events₁ events₂ t₁ t₂,
    m.admitted load s₁ → m.admitted load s₂ →
    m.completed load s₁ events₁ t₁ → m.completed load s₂ events₂ t₂ →
    m.answer s₁ = m.answer s₂ →
    m.status t₁ = m.status t₂ ∧
      ((m.answer s₁).2.isSome → ∀ i, i < 8 → m.outputByte s₁ t₁ i = m.outputByte s₂ t₂ i)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ events t, m.completed load s events t) ∧
  m.All (fun _ _ events _ => events.fetches.length ≤ 46 * 65535 + 20)

def Machine.PublicTrace (m : Machine p) : Prop :=
  m.All (fun load s events _ => events = trace p (m.publicView load s)) ∧
  ∀ load s₁ s₂ events₁ events₂ t₁ t₂,
    m.admitted load s₁ → m.admitted load s₂ →
    m.completed load s₁ events₁ t₁ → m.completed load s₂ events₂ t₂ →
    m.publicView load s₁ = m.publicView load s₂ → events₁ = events₂

def Machine.Timing (m : Machine p) : Prop :=
  ∀ (timing : Quic.Put24.Contract.Timing) env load s₁ s₂ events₁ events₂ t₁ t₂,
    m.admitted load s₁ → m.admitted load s₂ →
    m.completed load s₁ events₁ t₁ → m.completed load s₂ events₂ t₂ →
    m.publicView load s₁ = m.publicView load s₂ →
    duration timing env events₁ = duration timing env events₂

def Machine.Requirements (m : Machine p) : Requirements :=
  requirements
    { image := image p
      loading := LoadPreserved p
      status := m.All fun _ s _ t => m.status t = some (m.answer s).1
      capacity := m.All fun load s _ t =>
        ((m.publicView load s).path = .tooSmall ↔ m.status t = some 1)
      output := m.All fun _ s _ t => m.Output s t ∧ m.frame s t
      independence := m.ResultsIndependent
      rollback := m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s
      commits := m.All fun _ s _ t => m.status t = some 0 → m.Output s t
      footprint := m.All fun load s events _ =>
        Footprint p (m.publicView load s) (m.inputExtents s) events
      abi := m.All fun load s _ t => m.returned load s t
      execution := m.Execution
      trace := m.PublicTrace
      disclosure := m.All fun _ s _ t =>
        m.status t = some (m.answer s).1 ∧ m.Output s t ∧ m.frame s t
      timing := m.Timing
      interaction := m.All fun _ _ events _ =>
        (∀ e ∈ events.fetches, e.kind = .fetch) ∧
          ∀ e ∈ events.data, e.kind = .read ∨ e.kind = .write }

end Quic.ConnFindODCID.Registered
