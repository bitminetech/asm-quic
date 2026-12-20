import Expected.QuicPut24Contract
import Reference.QuicElicit

namespace Quic.Elicit.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

/-- Call offsets relative to the leaf and decoded continuation lengths. -/
def incoming : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0x485,4),(0x514,8),(0x964,8),(0x9d9,7),(0xac9,8),(0xbaa,8),
      (0xc8b,7),(0xeaa,8),(0xfd3,4),(0x1105,8),(0x14fe,5)]
  | .linuxRV =>
    [(0x390,2),(0x3fe,4),(0x850,4),(0x8f4,4),(0x99c,4),(0xa4e,4),
      (0xb00,4),(0xcdc,4),(0xddc,4),(0xedc,4),(0x1228,4)]
  | _ =>
    [(0x43c,4),(0x4c4,4),(0x958,4),(0x9bc,4),(0xa80,4),(0xb44,4),
      (0xc08,4),(0xe20,4),(0xf38,4),(0x104c,4),(0x1418,4)]

def LinkedCall (p : Profile) (load : Load p) (width : Nat) : Prop :=
  ∃ off, (off, width) ∈ incoming p ∧ load.linkedCall = load.linkedEntry + BitVec.ofNat 64 off

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 7
  | .linuxRV => 16
  | _ => 20

def retireSites : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0,4,6]
  | .linuxRV => [0,4,8,12,14]
  | _ => [0,4,8,12,16]

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(0,4),(4,2),(6,1)]
  | .linuxRV => [(0,4),(4,4),(8,4),(12,4),(14,2)]
  | _ => [(0,4),(4,4),(8,4),(12,4),(16,4)]

def trace (p : Profile) (k : Public) : List TraceEvent :=
  (retireSites p).map fun off =>
    (k.entry + BitVec.ofNat 64 off,
      if off = 0 then some (k.input, 8)
      else if p.stack = 8 ∧ off = 6 then some (k.stack, 8)
      else none,
      if off = (if p.stack = 8 then 0 else 8) then some (k.output, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, textSize p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.input, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (trace p k).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

/-- The flags word is the declared input and output state. The trace, status,
and marked word are the interface observations. Unrelated state and raw
scratch values are outside the interface disclosure. -/
structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  prior : State → Address
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s t

def Machine.word (m : Machine p) (s : m.State) : Address := Quic.Elicit.mark (m.prior s)

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  m.memory t = m.store s (m.word s) ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some (((m.word s) >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.fetched load s events t → events.length = (retireSites p).length

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → events = trace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some Quic.Elicit.status
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.All fun _ s t => ∀ v, m.word s = v →
      ∀ i, i < 8 → m.outputBytes s t i = some ((v >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s t => m.status t = some Quic.Elicit.status ∧ m.Output s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s t => m.status t = some Quic.Elicit.status ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

end Quic.Elicit.Registered
