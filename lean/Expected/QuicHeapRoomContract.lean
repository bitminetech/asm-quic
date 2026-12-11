import Expected.QuicHeapRoomCall
import Reference.QuicHeapRoom

namespace Quic.HeapRoom.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Public where
  entry : Address
  order : Address
  output : Address
  stack : Address
  continuation : Address

abbrev Input := BitVec 32

def fetchExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 20
  | .linuxRV => 20
  | _ => 28

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(0,2),(2,5),(7,3),(10,4),(14,3),(17,2),(19,1)]
  | .linuxRV => [(0,4),(4,4),(6,2),(8,2),(10,2),(12,4),(14,2),(16,4)]
  | _ => (List.range 7).map fun i => (4*i,4)

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let idle := fun off => (k.entry + BitVec.ofNat 64 off, none, none)
  let read := fun off addr width => (k.entry + BitVec.ofNat 64 off, some (addr,width), none)
  let write := fun off => (k.entry + BitVec.ofNat 64 off, none, some (k.output,8))
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [read 0 k.order 4, idle 2, idle 7, idle 10, write 14, idle 17, read 19 k.stack 8]
  | .linuxRV => [read 0 k.order 4, idle 4, idle 6, idle 10, write 12, idle 14, idle 16]
  | _ => [read 0 k.order 4, idle 4, idle 8, idle 12, write 16, idle 20, idle 24]

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.order, 4⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

inductive Observation where
  | fetch (event : Event)
  | data (event : Event)
  | retire (pc : Address)

/-- The profile's physical fetch granules, data accesses and retirements
    are represented in execution order, once for each modeled event. -/
def observations (p : Profile) (k : Public) : List Observation :=
  (trace p k).flatMap fun step =>
    ((fetches p k).filter (fun e => e.address == step.1 || (p == .linuxRV && step.1 == k.entry + 6 && e.address == k.entry + 8))).map Observation.fetch ++
    (dataAccesses [step]).map Observation.data ++ [Observation.retire step.1]

def timed (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) :
    List (Observation × Nat) :=
  (observations p k).map fun event => (event, match event with
    | .fetch access | .data access => timing.cost env access
    | .retire _ => timing.retireCost env)

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  input : State → Input
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s t

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  let word := result (m.input s)
  m.memory t = m.store s word ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some ((word >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events.length = (trace p (m.publicKey load s)).length

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → events = trace p (m.publicKey load s)

def Machine.LeafRequirements (m : Machine p) : Requirements := requirements
  { image := image p
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.All fun _ s t => ∀ input, m.input s = input →
      ∀ i, i < 8 → m.outputBytes s t i = some ((result input >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      timed timing env p (m.publicKey load s) = timed timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

def Machine.Requirements (m : Machine p) : Requirements :=
  { m.LeafRequirements with integrationClaims := RosterExpected ∧ ContinueExpected }

end Quic.HeapRoom.Registered
