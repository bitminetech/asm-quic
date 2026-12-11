import Expected.QuicRefStreamLayout
import Expected.QuicRefStreamImages

namespace Quic.RefStream.Registered

open Quic.Baseline Quic.Put24.Contract

structure Input where
  refOffset : Address
  table : Address
  count : Address
  index : BitVec 32
  used : BitVec 32
  generation : BitVec 16
  refGeneration : BitVec 16

def Input.slotOffset (x : Input) : Address := selected x.table x.index

def Input.path (x : Input) : Path := RefStream.path x.count x.index x.used x.generation x.refGeneration

def Input.word (x : Input) : Address :=
  result x.table x.count x.index x.refGeneration
    (fun _ => (x.used, x.generation.setWidth 32))

structure Public where
  entry : Address
  state : Address
  refWord : Address
  output : Address
  stack : Address
  continuation : Address
  refOffset : Address
  slotOffset : Address
  path : Path

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

def x86 (p : Profile) : Bool := p = .linuxX86 || p = .windowsX86 || p = .macosX86

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let idle := fun (off : Nat) => (k.entry + BitVec.ofNat 64 off, none, none)
  let read := fun (off : Nat) (address : Address) (width : Nat) =>
    (k.entry + BitVec.ofNat 64 off, some (address,width), none)
  let write := fun (off : Nat) => (k.entry + BitVec.ofNat 64 off, none, some (k.output,8))
  let ref := k.state + k.refOffset
  let slot := k.state + k.slotOffset
  let count := k.state + 936
  let table := k.state + 928
  let append := fun common slotPath generations miss suffix =>
    common ++ (if k.path = .outOfTable then [] else slotPath) ++
      (if k.path = .stale ∨ k.path = .live then generations else []) ++
      (if k.path = .live then [] else [miss]) ++ suffix
  if x86 p then
    append [read 0 k.refWord 8, idle 3, read 6 (ref + 4) 4, read 10 count 8, idle 17]
      [idle 19, read 26 table 8, idle 33, read 37 (slot + 4) 4, idle 42]
      [read 44 slot 2, read 48 (ref + 2) 2, idle 52] (idle 54)
      [write 57, idle 60, read 62 k.stack 8]
  else if p = .linuxRV then
    append [read 0 k.refWord 8, idle 2, read 4 (ref + 4) 4, read 8 count 8, idle 12]
      [read 16 table 8, idle 20, idle 24, idle 28, idle 30, read 34 (slot + 4) 4, idle 38]
      [read 42 slot 2, read 46 (ref + 2) 2, idle 50] (idle 54)
      [write 56, idle 60, idle 62]
  else
    append [read 0 k.refWord 8, idle 4, read 8 (ref + 4) 4, read 12 count 8, idle 16, idle 20]
      [read 24 table 8, idle 28, idle 32, idle 36, idle 40, read 44 (slot + 4) 4, idle 48]
      [read 52 slot 2, read 56 (ref + 2) 2, idle 60, idle 64] (idle 68)
      [write 72, idle 76, idle 80]

def codeExtent (p : Profile) : Nat :=
  (image p).length + if p = .linuxRV then rvFetchPadding.length else 0

def fetchSites (p : Profile) : List (Nat × Nat) :=
  if x86 p then
    [(0,3),(3,3),(6,4),(10,7),(17,2),(19,7),(26,7),(33,4),(37,5),
     (42,2),(44,4),(48,4),(52,2),(54,3),(57,3),(60,2),(62,1)]
  else if p = .linuxRV then
    [(0,4),(2,2),(4,4),(8,4),(12,4),(16,4),(20,4),(24,4),(28,4),(30,2),(32,2),
     (34,2),(36,2),(38,2),(40,2),(42,2),(44,2),(46,2),(48,2),(50,2),(52,2),
     (54,2),(56,4),(60,4),(62,2)]
  else (List.range 21).map (fun i => (4 * i,4))

def fetchEventsAt (p : Profile) (entry pc : Address) : List Event :=
  let offset := (pc - entry).toNat
  if p = .linuxRV ∧ offset ∈ [30,34,38,42,46,50] then
    [⟨.fetch, pc, 2⟩, ⟨.fetch, pc + 2, 2⟩]
  else
    ((fetchSites p).filter (fun (a, _) => a == offset)).map (fun (_, n) => ⟨.fetch, pc, n⟩)

def datums (step : TraceEvent) : List Event :=
  (step.2.1.toList.map fun (addr,n) => ⟨.read, addr,n⟩) ++
    (step.2.2.toList.map fun (addr,n) => ⟨.write, addr,n⟩)


inductive Observation where
  | fetch (event : Event)
  | data (event : Event)
  | retire (pc : Address)

def observations (p : Profile) (k : Public) : List Observation :=
  (trace p k).flatMap fun step =>
    (fetchEventsAt p k.entry step.1).map Observation.fetch ++
      (datums step).map Observation.data ++ [Observation.retire step.1]

def timed (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) :
    List (Observation × Nat) :=
  (observations p k).map fun event => (event, match event with
    | .fetch access | .data access => timing.cost env access
    | .retire _ => timing.retireCost env)

def Footprint (p : Profile) (k : Public) (stateSize : Nat) : Prop :=
  ∀ step ∈ trace p k,
    (∀ e ∈ fetchEventsAt p k.entry step.1, Fits ⟨k.entry, codeExtent p⟩ e) ∧
    (∀ e ∈ datums step, match e.kind with
      | .read => Fits ⟨k.refWord, 8⟩ e ∨ Fits ⟨k.state, stateSize⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
      | .write => Fits ⟨k.output, 8⟩ e
      | .fetch => False)

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  stateSize : State → Nat
  fetched : Load p → State → List TraceEvent → State → Prop
  input : State → Input
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s es t, m.admitted load s → m.fetched load s es t → P load s t

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  let word := (m.input s).word
  m.memory t = m.store s word ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some ((word >>> (8 * i)).setWidth 8)

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s es t, m.admitted load s → m.fetched load s es t → es = trace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := image p
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.All fun _ s t => ∀ v, m.input s = v →
      ∀ i, i < 8 → m.outputBytes s t i = some ((v.word >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s) (m.stateSize s)
    abi := m.All m.returned
    execution :=
      (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
      ∀ load s es t, m.admitted load s → m.fetched load s es t →
        es.length ≤ 21 ∧ es.length = (trace p (m.publicKey load s)).length
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      timed timing env p (m.publicKey load s) = timed timing env p (m.publicKey load other)
    interaction := m.All fun load s _ => ∀ step ∈ trace p (m.publicKey load s), ∀ e ∈ datums step,
      e.kind = .read ∨ e.kind = .write }

end Quic.RefStream.Registered

