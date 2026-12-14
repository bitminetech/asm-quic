import Expected.QuicMayElicitResources

namespace Quic.MayElicit.Contract

open Quic.Baseline Quic.Put24.Contract Resources

abbrev Observations := List (Option (List Event))

def planned (p : Profile) (k : Key) : Observations :=
  (prefixRows p).map (fun row => some ((row.spans p .gate).map (Span.event k))) ++
  (ringRows p).map (fun row => some ((row.spans p .ring).map (Span.event k))) ++
  (suffixRows p).map (fun row => some ((row.spans p .gate).map (Span.event k)))

def flatten (obs : Observations) : List Event := obs.flatMap (·.getD [])

def elapsed (clock : Timing) (env : clock.Environment) (obs : Observations) :=
  obs.length * clock.retireCost env + ((flatten obs).map (clock.cost env)).sum

/-- The load record describes the gate's direct call into the ring. Both
symbols belong to the same image. The original entry PC has the same slide. -/
structure Binding (p : Profile) (load : Load p) (k : Key) : Prop where
  entry : k.base .gate = (coordinates p).gate + load.slide
  noWrap : (k.base .gate).toNat = ((coordinates p).gate.toNat : Int) + load.slide.toInt
  ring : k.base .ring = load.actualEntry
  linkedRing : load.linkedEntry = (coordinates p).ring
  linkedCall : load.linkedCall = (coordinates p).call

structure Machine (p : Profile) where
  Entry : Type
  State : Type
  image : List UInt8
  load : Entry → Load p
  publicKey : Entry → Key
  input : Entry → Input
  grant : Entry → Access → Address → Prop
  ready : Entry → Prop
  run : Entry → Observations → State → Prop
  callee : Entry → Prop
  status : State → Option Address
  returned : Entry → State → Prop
  exactMemory : Entry → State → Address → Prop
  byte : Entry → State → Nat → Option (BitVec 8)
  unchanged : Entry → State → Prop

def Machine.Admitted (m : Machine p) (a : m.Entry) : Prop :=
  m.ready a ∧ Binding p (m.load a) (m.publicKey a) ∧ Lease p (m.publicKey a) (m.grant a)

def Machine.All (m : Machine p) (P : m.Entry → Observations → m.State → Prop) : Prop :=
  ∀ a obs t, m.Admitted a → m.run a obs t → P a obs t

def Machine.result (m : Machine p) (a : m.Entry) := (decisionWord (m.input a)).toBitVec

def Machine.Output (m : Machine p) (a : m.Entry) (t : m.State) : Prop :=
  m.exactMemory a t (m.result a) ∧ (m.result a = 0 ∨ m.result a = 1) ∧
    ∀ i, i < 8 → m.byte a t i = some (((m.result a) >>> (8*i)).setWidth 8)

def Machine.Complete (m : Machine p) : Prop :=
  (∀ a, m.Admitted a → ∃ obs t, m.run a obs t) ∧
    m.All fun _ obs _ => obs.length = steps p ∧ none ∉ obs

def Machine.Trace (m : Machine p) : Prop :=
  m.All (fun a obs _ => obs = planned p (m.publicKey a) ∧ flatten obs = events p (m.publicKey a)) ∧
  ∀ a b left right t u, m.Admitted a → m.Admitted b → m.publicKey a = m.publicKey b →
    m.run a left t → m.run b right u → left = right

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := ∀ a, m.Admitted a →
      (m.publicKey a).base .gate + callOffset p = (m.load a).actualCall ∧
      (m.load a).actualCall + (m.load a).displacement = (m.publicKey a).base .ring
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun a _ t => m.Output a t
    independence := ∀ a b left right t u, m.Admitted a → m.Admitted b →
      m.input a = m.input b → m.run a left t → m.run b right u →
      ∀ i, i < 8 → m.byte a t i = m.byte b u i
    rollback := m.All fun a _ t => m.status t ≠ some 0 → m.unchanged a t
    commits := m.All fun a _ t => m.status t = some 0 ∧ m.Output a t
    footprint := m.All fun a obs _ => flatten obs = events p (m.publicKey a) ∧
      Lease p (m.publicKey a) (m.grant a) ∧ Bounds p (m.publicKey a) (m.grant a)
    abi := m.All fun a _ t => m.returned a t
    execution := m.Complete
    trace := m.Trace
    disclosure := m.All fun a _ t => m.status t = some 0 ∧ m.Output a t
    timing := ∀ clock env a b left right t u, m.Admitted a → m.Admitted b →
      m.publicKey a = m.publicKey b → m.run a left t → m.run b right u →
      elapsed clock env left = elapsed clock env right
    interaction := m.All fun a obs _ => m.callee a ∧
      ∀ e ∈ flatten obs, e.kind = .fetch ∨ e.kind = .read ∨ e.kind = .write }

end Quic.MayElicit.Contract
