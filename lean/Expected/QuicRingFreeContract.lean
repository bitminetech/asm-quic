import Expected.QuicPut24Contract
import Reference.QuicRingFree

namespace Quic.RingFree.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 26
  | .linuxRV => 24
  | _ => 28

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(0,7),(7,7),(14,3),(17,3),(20,3),(23,2),(25,1)]
  | .linuxRV => [(0,4),(4,4),(8,4),(12,4),(16,4),(18,2),(20,4)]
  | _ => [(0,4),(4,4),(8,4),(12,4),(16,4),(20,4),(24,4)]

def trace (p : Profile) (k : Public) : List TraceEvent :=
  (fetchSites p).map fun (off, _) =>
    (k.entry + BitVec.ofNat 64 off,
      if off = (if p = .linuxRV then 4 else 0) then some (k.input + 0x8a8, 8)
      else if off = (if p.stack = 8 then 7 else if p = .linuxRV then 8 else 4) then
        some (k.input + 0x898, 8)
      else if p.stack = 8 ∧ off = 25 then some (k.stack, 8)
      else none,
      if off = (if p.stack = 8 then 20 else 16) then some (k.output, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, textSize p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.input, 2224⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (trace p k).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

def result (count capacity : Address) : Address :=
  (Quic.RingFree.available (UInt64.ofBitVec count) (UInt64.ofBitVec capacity)).toBitVec

/-- The two ring fields and the prior output bytes are private. This machine
exposes the result word through its exact output update, status zero through
the ABI, and the public trace through the fetched relation. -/
structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  count : State → Address
  capacity : State → Address
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s t

def Machine.word (m : Machine p) (s : m.State) : Address := result (m.count s) (m.capacity s)

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  m.memory t = m.store s (m.word s) ∧
    ∀ i, i < 8 → m.outputBytes s t i = some (((m.word s) >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.fetched load s events t → events.length = 7

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → events = trace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.All fun _ s t => ∀ v, m.word s = v →
      ∀ i, i < 8 → m.outputBytes s t i = some ((v >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

end Quic.RingFree.Registered
