import Expected.QuicStreamFindTrace

namespace Quic.StreamFind.Registered

open Quic.Baseline Quic.Put24.Contract

structure Public where
  entry : Address
  continuation : Address
  buffers : BufferAddresses
  table : Address
  query : Address
  slots : List Slot
  stateSize : Nat

def Public.word (k : Public) : Address := result k.table k.query k.slots

structure Trace where
  pcs : List Address
  reads : List (Address × Nat)
  writes : List (Address × Nat)
  deriving DecidableEq

def trace (p : Profile) (k : Public) : Trace :=
  ⟨(pathPCs p k.query k.slots).map (fun offset => k.entry + BitVec.ofNat 64 offset),
    expectedReads k.buffers p k.table k.query k.slots, [(k.buffers.output, 8)]⟩

def fetches (p : Profile) (k : Public) : List Event :=
  (pathPCs p k.query k.slots).flatMap fun off =>
    ((instructions p).filter (fun site => site.1 = off)).flatMap fun (offset, width) =>
      let pc := k.entry + BitVec.ofNat 64 offset
      if p = .linuxRV then
        if pc.toNat % 4 = 0 then [⟨.fetch, pc, 4⟩]
        else if width = 2 then [⟨.fetch, pc, 2⟩]
        else [⟨.fetch, pc, 2⟩, ⟨.fetch, pc + 2, 2⟩]
      else [⟨.fetch, pc, width⟩]

def dataEvents (t : Trace) : List Event :=
  (t.reads.map fun (a, n) => ⟨.read, a, n⟩) ++ (t.writes.map fun (a, n) => ⟨.write, a, n⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, (fetchImage p).length⟩ e) ∧
  ∀ e ∈ dataEvents (trace p k), match e.kind with
    | .read => Fits ⟨k.buffers.state,k.stateSize⟩ e ∨ Fits ⟨k.buffers.head,8⟩ e ∨
      Fits ⟨k.buffers.query,8⟩ e ∨ Fits ⟨k.buffers.stack,p.stack⟩ e
    | .write => Fits ⟨k.buffers.output,8⟩ e
    | .fetch => False

/-- The trace determines all modeled instruction, RAM and retirement costs.
The platform supplies value-independent instruction costs for the active
hardware and the same public execution history. -/
def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  let path := trace p k
  path.pcs.length * timing.retireCost env +
    ((fetches p k ++ dataEvents path).map (timing.cost env)).sum

def LoadedCall (p : Profile) (load : Load p) (continuation : Address)
    (read : Address → BitVec 8) (execute : Address → Nat → Prop) : Prop :=
  load.linkedEntry = BitVec.ofNat 64 (linkedEntry p) ∧
  ∃ site ∈ inbound p,
    load.linkedCall = BitVec.ofNat 64 site.address ∧
    continuation = load.actualCall + BitVec.ofNat 64 p.callLength ∧
    execute load.actualCall site.instruction.length ∧
    execute continuation site.resumeLoad.length ∧
    (∀ i : Fin site.instruction.length,
      read (load.actualCall + BitVec.ofNat 64 i.val) = site.instruction[i.val].toBitVec) ∧
    (∀ i : Fin site.resumeLoad.length,
      read (continuation + BitVec.ofNat 64 i.val) = site.resumeLoad[i.val].toBitVec)

structure Extents (p : Profile) (k : Public) : Prop where
  state : (Region.mk k.buffers.state k.stateSize).Valid
  stateMetadata : 936 ≤ k.stateSize
  head : (Region.mk k.buffers.head 8).Valid
  query : (Region.mk k.buffers.query 8).Valid
  output : (Region.mk k.buffers.output 8).Valid
  stack : p.stack = 8 → (Region.mk k.buffers.stack 8).Valid
  text : (Region.mk k.entry (fetchImage p).length).Valid
  stateSeparated : (Region.mk k.buffers.output 8).Disjoint ⟨k.buffers.state,k.stateSize⟩
  headSeparated : (Region.mk k.buffers.output 8).Disjoint ⟨k.buffers.head,8⟩
  querySeparated : (Region.mk k.buffers.output 8).Disjoint ⟨k.buffers.query,8⟩
  stackSeparated : (Region.mk k.buffers.output 8).Disjoint ⟨k.buffers.stack,p.stack⟩
  codeSeparated : (Region.mk k.buffers.output 8).Disjoint ⟨k.entry,(fetchImage p).length⟩
  outputCode : ∀ i j, i < (fetchImage p).length → j < 8 →
    k.entry + BitVec.ofNat 64 i ≠ k.buffers.output + BitVec.ofNat 64 j
  resumeOutside : ∀ i, i < (fetchImage p).length →
    k.entry + BitVec.ofNat 64 i ≠ k.continuation

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  key : Load p → State → Public
  completed : Load p → State → Trace → State → Prop
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.completed load s events t → P load s t

def Machine.Output (m : Machine p) (load : Load p) (s t : m.State) : Prop :=
  let word := (m.key load s).word
  m.memory t = m.store s word ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some ((word >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.completed load s (trace p (m.key load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.completed load s events t →
      events.pcs.length ≤ 9 * (m.key load s).slots.length + 10

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s events t, m.admitted load s → m.completed load s events t → events = trace p (m.key load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := image p
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All m.Output
    independence := m.All fun load s t => ∀ key, m.key load s = key →
      ∀ i, i < 8 → m.outputBytes s t i = some ((key.word >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun load s t => m.status t = some 0 ∧ m.Output load s t
    footprint := m.All fun load s _ => Footprint p (m.key load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.key load s = m.key load other →
      trace p (m.key load s) = trace p (m.key load other)
    disclosure := m.All fun load s t => m.status t = some 0 ∧ m.Output load s t
    timing := ∀ timing env load s other, m.key load s = m.key load other →
      duration timing env p (m.key load s) = duration timing env p (m.key load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataEvents (trace p (m.key load s)), e.kind = .read ∨ e.kind = .write }

end Quic.StreamFind.Registered
