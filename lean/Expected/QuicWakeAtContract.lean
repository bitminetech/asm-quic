import Expected.QuicWakeAtImages
import Reference.QuicWakeAt

namespace Quic.WakeAt.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Public where
  entry : Address
  input : Address
  output : Address
  stack : Address
  continuation : Address
  time : Address
  wake : Address

abbrev earlier (k : Public) : Prop := k.time < k.wake

def fetchExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 14
  | .linuxRV => 16
  | _ => 28

def fetchSites (p : Profile) (k : Public) : List (Nat × Nat) :=
  let update := decide (earlier k)
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,3),(3,3),(6,2)] ++ (if update then [(8,3)] else []) ++ [(11,2),(13,1)]
  | .linuxRV =>
    [(0,4),(2,2),(4,4)] ++ (if update then [(8,4)] else []) ++ [(10,2),(12,4)]
  | _ =>
    [(0,4),(4,4),(8,4),(12,4)] ++ (if update then [(16,4)] else []) ++ [(20,4),(24,4)]

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let idle : Nat → TraceEvent := fun off => (k.entry + BitVec.ofNat 64 off, none, none)
  let read : Nat → Address → TraceEvent := fun off addr => (k.entry + BitVec.ofNat 64 off, some (addr,8), none)
  let write : Nat → TraceEvent := fun off => (k.entry + BitVec.ofNat 64 off, none, some (k.output,8))
  let update := decide (earlier k)
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [read 0 k.input, read 3 k.output, idle 6] ++
      (if update then [write 8] else []) ++ [idle 11, read 13 k.stack]
  | .linuxRV => [read 0 k.input, read 2 k.output, idle 4] ++
      (if update then [write 8] else []) ++ [idle 10, idle 12]
  | _ => [read 0 k.input, read 4 k.output, idle 8, idle 12] ++
      (if update then [write 16] else []) ++ [idle 20, idle 24]

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p k).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.input, 8⟩ e ∨ Fits ⟨k.output, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (trace p k).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  time : State → Address
  wake : State → Address
  memory : State → Memory
  store : State → Address → Memory
  resultWord : State → State → Address
  frame : State → State → Prop
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s t

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  let word := deadline (m.time s) (m.wake s)
  m.memory t = (if m.time s < m.wake s then m.store s word else m.memory s) ∧
    m.frame s t ∧ m.resultWord s t = word

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events.length = (trace p (m.publicKey load s)).length

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → events = trace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := image p
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.All fun _ s t => ∀ time wake, m.time s = time → m.wake s = wake →
      m.resultWord s t = deadline time wake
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

end Quic.WakeAt.Registered
