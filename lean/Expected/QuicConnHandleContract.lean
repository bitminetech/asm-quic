import Expected.QuicConnHandleImages
import Reference.QuicConnHandle

namespace Quic.ConnHandle.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Public where
  entry : Address
  table : Address
  generation : Address
  output : Address
  stack : Address
  continuation : Address

structure Input where
  table : Address
  slot : Address
  generation : BitVec 32

def Input.word (x : Input) : Address := result x.table x.slot x.generation

def fetchExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 40
  | _ => 52

def widths : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,3),(3,3),(6,7),(13,3),(16,7),(23,4),(27,4),(31,3),(34,3),(37,2),(39,1)]
  | _ => (List.range 13).map fun i => (4 * i, 4)

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let idle := fun off => (k.entry + BitVec.ofNat 64 off, none, none)
  let read := fun off addr width => (k.entry + BitVec.ofNat 64 off, some (addr,width), none)
  let write := fun off => (k.entry + BitVec.ofNat 64 off, none, some (k.output,8))
  (widths p).map fun (off, _) =>
    match p with
    | .linuxX86 | .windowsX86 | .macosX86 =>
      if off = 6 then read off k.table 8 else if off = 13 then read off k.generation 4 else
      if off = 34 then write off else if off = 39 then read off k.stack 8 else idle off
    | _ =>
      if off = 0 then read off k.table 8 else if off = 12 then read off k.generation 4 else
      if off = 40 then write off else idle off

def fetches (p : Profile) (k : Public) : List Event :=
  (widths p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (output : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p,
      load.linkedCall = linkedEntry p + BitVec.ofInt 64 site.offset ∧
      let bytes := site.setup ++ site.call ++ site.continuation
      let base := load.actualCall - BitVec.ofNat 64 site.setup.length
      (Region.mk base bytes.length).Valid ∧ executable base bytes.length ∧
      (Region.mk output 8).Disjoint ⟨base, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (base + BitVec.ofNat 64 i) = bytes[i].toBitVec

def StateLayout (x : Input) (base output : Address) : Prop :=
  ∃ position : Quic.ConnIndex.Layout x.table x.slot,
    position.connection.stateBase = base ∧
    (Region.mk output 8).Disjoint ⟨base, position.connection.stateSize⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.table, 8⟩ e ∨ Fits ⟨k.generation, 4⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

inductive Observation where
  | fetch (event : Event)
  | data (event : Event)
  | retire (pc : Address)

/-- The profile's physical fetch granules, data accesses and retirements
    are represented in execution order, once for each modeled event. -/
def observations (p : Profile) (k : Public) : List Observation :=
  ((fetches p k).zip (trace p k)).flatMap fun (fetch, step) =>
    [Observation.fetch fetch] ++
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
  let word := (m.input s).word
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
      ∀ i, i < 8 → m.outputBytes s t i = some ((input.word >>> (8 * i)).setWidth 8)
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

def Machine.Requirements (m : Machine p) : Requirements := m.LeafRequirements

end Quic.ConnHandle.Registered
