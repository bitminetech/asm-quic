import Expected.QuicPut24Contract
import Requirements.QuicRd8

namespace Quic.Rd8.Registered

open Quic.Baseline Quic.Put24.Contract

/-- Addresses and the single public branch bit suffice to reproduce the trace. -/
structure Public where
  entry : Word
  input : Word
  count : Word
  output : Word
  stack : Word
  continuation : Word
  enough : Bool

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 21
  | .linuxRV => 24
  | _ => 36

def maxSteps : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 6
  | _ => 7

/-- Sail may read an aligned word before splitting an unaligned fetch.
The terminal fetch at +20 can read the first two bytes of the padding. -/
def fetchSites (p : Profile) (enough : Bool) : List (Nat × Nat) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,4),(4,2)] ++ if enough then [(6,3),(9,3),(12,2),(14,1)] else [(15,5),(20,1)]
  | .linuxArm | .windowsArm | .macosArm =>
    [(0,4),(4,4),(8,4)] ++ if enough then [(12,4),(16,4),(20,4),(24,4)] else [(28,4),(32,4)]
  | .linuxRV =>
    [(0,4),(2,2),(4,4)] ++
      if enough then [(8,4),(12,4),(14,2),(16,4)] else [(18,2),(20,4)]

def trace (p : Profile) (k : Public) : List TraceEvent :=
  (fetchSites p k.enough).map fun (off, _) =>
    (relativeAddress k.entry off,
      if off = 0 then some (k.count, 8)
      else if k.enough && off == (if p.stack = 8 then 6 else if p = .linuxRV then 8 else 12) then
        some (k.input, 1)
      else if p.stack = 8 ∧ (off = 14 ∨ off = 20) then some (k.stack, 8)
      else none,
      if k.enough && off == (if p.stack = 8 then 9 else if p = .linuxRV then 12 else 16)
      then some (k.output, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p k.enough).map fun (off, width) => ⟨.fetch, relativeAddress k.entry off, width⟩

def dataAccesses (p : Profile) (k : Public) : List Event :=
  [⟨.read, k.count, 8⟩] ++
    (if k.enough then [⟨.read, k.input, 1⟩, ⟨.write, k.output, 8⟩] else []) ++
    (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else [])

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, textSize p⟩ e) ∧
  (∀ e ∈ dataAccesses p k, match e.kind with
    | .read => Fits ⟨k.count, 8⟩ e ∨ Fits ⟨k.input, 1⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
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
  byte : State → BitVec 8
  memory : State → Memory
  store : State → Word → Memory
  status : State → Option Word
  returned : Load p → State → State → Prop

def Machine.ref (m : Machine p) (s : m.State) : m.Memory :=
  writeReference (m.count s) (fun _ => m.byte s) 0 (m.memory s) (m.store s)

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
    output := m.All fun _ s t => m.memory t = m.ref s
    independence := m.All fun _ s t => ∀ v, sufficient (m.count s) →
      decodeField (m.count s) (fun _ => m.byte s) 0 = some v →
      m.memory t = m.store s (BitVec.ofNat 64 v)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s t => (m.status t = some 0 ↔ sufficient (m.count s)) ∧ m.memory t = m.ref s
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s t =>
      m.status t = some (statusWord (m.count s)) ∧ m.memory t = m.ref s
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses p (m.publicKey load s), e.kind = .read ∨ e.kind = .write }

end Quic.Rd8.Registered
