import Expected.QuicPut24Contract
import Requirements.QuicRd24

namespace Quic.Rd24.Registered

open Quic.Baseline Quic.Put24.Contract

/-- The independently accessible extent is public. Only its comparison with three affects the trace. -/
structure Public where
  entry : Word
  input : Word
  count : Word
  output : Word
  stack : Word
  continuation : Word
  available : Word

def Public.enough (k : Public) : Bool := decide (sufficient k.available)

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 39
  | .linuxRV => 40
  | _ => 56

def maxSteps : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 12
  | .linuxRV => 13
  | _ => 12

/-- Sail may read an aligned word before splitting an unaligned fetch.
An aligned compressed fetch at +36 reads two bytes of following padding. -/
def fetchSites (p : Profile) (enough : Bool) : List (Nat × Nat) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,4),(4,2)] ++
      if enough then [(6,3),(9,3),(12,4),(16,3),(19,2),(21,4),(25,2),(27,3),(30,2),(32,1)] else [(33,5),(38,1)]
  | .linuxArm | .windowsArm | .macosArm =>
    [(0,4),(4,4),(8,4)] ++
      if enough then [(12,4),(16,4),(20,4),(24,4),(28,4),(32,4),(36,4),(40,4),(44,4)] else [(48,4),(52,4)]
  | .linuxRV =>
    [(0,4),(2,2),(4,4)] ++
      if enough then [(8,4),(12,4),(16,4),(20,4),(22,2),(24,4),(26,2),(28,4),(30,2),(32,4)] else [(34,2),(36,4)]

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let first := if p.stack = 8 then 6 else if p = .linuxRV then 8 else 12
  let second := if p.stack = 8 ∨ p = .linuxRV then 12 else 16
  let third := if p.stack = 8 then 21 else if p = .linuxRV then 16 else 20
  let write := if p.stack = 8 then 27 else if p = .linuxRV then 28 else 36
  (fetchSites p k.enough).map fun (off, _) =>
    (relativeAddress k.entry off,
      if off = 0 then some (k.count, 8)
      else if k.enough && off == first then some (k.input, 1)
      else if k.enough && off == second then some (k.input + 1, 1)
      else if k.enough && off == third then some (k.input + 2, 1)
      else if p.stack = 8 ∧ (off = 32 ∨ off = 38) then some (k.stack, 8)
      else none,
      if k.enough && off == write then some (k.output, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p k.enough).map fun (off, width) => ⟨.fetch, relativeAddress k.entry off, width⟩

def dataAccesses (p : Profile) (k : Public) : List Event :=
  [⟨.read, k.count, 8⟩] ++
    (if k.enough then
      [⟨.read, k.input, 1⟩, ⟨.read, k.input + 1, 1⟩, ⟨.read, k.input + 2, 1⟩, ⟨.write, k.output, 8⟩]
     else []) ++
    (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else [])

def observedData (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, textSize p⟩ e) ∧
  (∀ e ∈ observedData (trace p k), match e.kind with
    | .read => Fits ⟨k.count, 8⟩ e ∨ Fits ⟨k.input, 3⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (trace p k).length * timing.retireCost env +
    (((fetches p k) ++ (dataAccesses p k)).map (timing.cost env)).sum

/-- Instantiate the common baseline over each ISA's own fetched relation and
native memory type. The full returned memory equals the exact reference effect. -/
structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  count : State → Word
  readByte : State → Word → BitVec 8
  memory : State → Memory
  store : State → Word → Memory
  status : State → Option Word
  returned : Load p → State → State → Prop

def Machine.ref (m : Machine p) (load : Load p) (s : m.State) : m.Memory :=
  writeReference (m.count s) (m.readByte s) (m.publicKey load s).input (m.memory s) (m.store s)

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s t, m.admitted load s → m.fetched load s (trace p (m.publicKey load s)) t → P load s t

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
  m.All (fun load s _ => (trace p (m.publicKey load s)).length ≤ maxSteps p)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ s t => m.status t = some (statusWord (m.count s))
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun load s t => m.memory t = m.ref load s
    independence := m.All fun load s t => ∀ v, sufficient (m.count s) →
      decodeField (m.count s) (m.readByte s) (m.publicKey load s).input = some v →
      m.memory t = m.store s (BitVec.ofNat 64 v)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun load s t => (m.status t = some 0 ↔ sufficient (m.count s)) ∧ m.memory t = m.ref load s
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun load s t =>
      m.status t = some (statusWord (m.count s)) ∧ m.memory t = m.ref load s
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses p (m.publicKey load s), e.kind = .read ∨ e.kind = .write }

end Quic.Rd24.Registered
