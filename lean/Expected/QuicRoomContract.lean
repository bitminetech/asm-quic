import Expected.QuicPut24Contract
import Reference.QuicRoom

namespace Quic.Room.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Key where
  entry : Address
  actions : Address
  reserve : Address
  output : Address
  stack : Address
  continuation : Address
  deriving DecidableEq

def readAccesses (p : Profile) (k : Key) : List (Address × Nat) :=
  [(k.actions, 8), (k.actions + 16, 8), (k.reserve, 8)] ++
    if p.stack = 8 then [(k.stack, 8)] else []

def Reads (trace : List TraceEvent) := trace.filterMap fun (_, read, _) => read
def Writes (trace : List TraceEvent) := trace.filterMap fun (_, _, write) => write

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Key
  fetched : Load p → State → List TraceEvent → State → Prop
  fetches : Load p → List TraceEvent → List Event
  size : State → Address
  count : State → Address
  reserve : State → Address
  memory : State → Memory
  store : State → Address → Memory
  outputByte : State → State → Nat → Option (BitVec 8)
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → List TraceEvent → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s events t

def Machine.word (m : Machine p) (s : m.State) : Address :=
  Quic.Room.word (m.size s) (m.count s) (m.reserve s)

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  m.memory t = m.store s (m.word s) ∧
    ∀ i, i < 8 → m.outputByte s t i = some (((m.word s) >>> (8 * i)).setWidth 8)

def Machine.Access (m : Machine p) (load : Load p) (s : m.State)
    (events : List TraceEvent) : Prop :=
  let k := m.publicKey load s
  Reads events = readAccesses p k ∧ Writes events = [(k.output, 8)] ∧
  ∀ e ∈ m.fetches load events, Fits ⟨k.entry, m.image.length⟩ e

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ events t, m.fetched load s events t) ∧
    m.All fun _ _ events _ => events.length ≤ 12

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s other events alternate t u, m.admitted load s → m.admitted load other →
    m.fetched load s events t → m.fetched load other alternate u →
    m.publicKey load s = m.publicKey load other →
    events = alternate ∧ m.fetches load events = m.fetches load alternate

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ _ t => m.status t = some 0
    capacity := m.All fun _ _ _ t => m.status t = some 0
    output := m.All fun _ s _ t => m.Output s t
    independence := m.All fun _ s _ t => ∀ v, m.word s = v →
      ∀ i, i < 8 → m.outputByte s t i = some ((v >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s _ t => m.status t = some 0 ∧ m.Output s t
    footprint := m.All fun load s events _ => m.Access load s events
    abi := m.All fun load s _ t => m.returned load s t
    execution := m.Execution
    trace := m.Trace
    disclosure := m.All fun _ s _ t => m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing : Timing, ∀ env : timing.Environment,
      ∀ load s other events alternate t u, m.admitted load s → m.admitted load other →
        m.fetched load s events t → m.fetched load other alternate u →
        m.publicKey load s = m.publicKey load other →
        events.length * timing.retireCost env +
          ((m.fetches load events).map (timing.cost env)).sum =
        alternate.length * timing.retireCost env +
          ((m.fetches load alternate).map (timing.cost env)).sum
    interaction := m.All fun load s events _ => m.Access load s events }

end Quic.Room.Registered
