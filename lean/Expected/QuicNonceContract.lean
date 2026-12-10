import Expected.QuicPut24Contract
import Reference.QuicNonce

namespace Quic.Nonce.Registered

open Quic.Baseline Quic.Put24.Contract

structure Key where
  entry : Address
  keys : Address
  number : Address
  output : Address
  stack : Address
  continuation : Address

def instructionCount : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 14
  | .linuxRV => 82
  | _ => 12

def imageSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 46
  | .linuxRV => 60
  | _ => 48

def continuationLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | .linuxRV => 2
  | _ => 4

def callSize (p : Profile) : Nat := p.callLength + continuationLength p

def rvLoop : List Nat := [24,28,30,34,38,42,46,48,50]

def offsets : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0,4,7,10,13,16,20,23,27,30,33,36,43,45]
  | .linuxRV => [0,2,6,10,12,14,18,20] ++ (List.replicate 8 rvLoop).flatten ++ [54,56]
  | _ => [0,4,8,12,16,20,24,28,32,36,40,44]

/-- Word-aligned RV64 fetches read four bytes even for compressed opcodes.
A non-word-aligned fetch reads two halfwords only for a 32-bit instruction. -/
def rvGranules (off : Nat) : List (Nat × Nat) :=
  if off % 4 = 0 then [(off,4)]
  else if off ∈ [2,6,14,30,34,38,42,50] then [(off,2),(off+2,2)]
  else [(off,2)]

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,4),(4,3),(7,3),(10,3),(13,3),(16,4),(20,3),(23,4),(27,3),(30,3),(33,3),(36,7),(43,2),(45,1)]
  | .linuxRV => (offsets .linuxRV).flatMap rvGranules
  | p => (offsets p).map (fun off => (off,4))

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

def trace (p : Profile) (k : Key) : List TraceEvent :=
  let step (off : Nat) (read write : Option (Address × Nat)) : TraceEvent :=
    (k.entry + BitVec.ofNat 64 off, read, write)
  let idle := fun off => step off none none
  let read := fun off a w => step off (some (a,w)) none
  let write := fun off a w => step off none (some (a,w))
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [read 0 (k.keys+16) 8, read 4 (k.keys+24) 4, read 7 k.number 8,
     idle 10, idle 13, idle 16, idle 20, idle 23, idle 27,
     write 30 k.output 8, write 33 (k.output+8) 4, write 36 (k.output+12) 4,
     idle 43, read 45 k.stack 8]
  | .linuxRV =>
    [read 0 (k.keys+16) 8, read 2 (k.keys+24) 4, read 6 k.number 8,
     write 10 k.output 8, write 12 (k.output+8) 4, write 14 (k.output+12) 4, idle 18, idle 20] ++
    (List.range 8).flatMap (fun i =>
      let byte := k.output + BitVec.ofNat 64 (4+i)
      [idle 24, idle 28, read 30 byte 1, idle 34, idle 38, write 42 byte 1, idle 46, idle 48, idle 50]) ++
    [idle 54, idle 56]
  | _ =>
    [read 0 (k.keys+16) 8, read 4 (k.keys+24) 4, read 8 k.number 8,
     idle 12, idle 16, idle 20, idle 24, write 28 k.output 8,
     write 32 (k.output+8) 4, write 36 (k.output+12) 4, idle 40, idle 44]

def fetches (p : Profile) (k : Key) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def accessEvents (events : List TraceEvent) : List Event :=
  events.flatMap fun (_, read, write) =>
    (read.toList.map fun (a,w) => ⟨.read,a,w⟩) ++ (write.toList.map fun (a,w) => ⟨.write,a,w⟩)

def Footprint (p : Profile) (k : Key) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, imageSize p⟩ e) ∧
  ∀ e ∈ accessEvents (trace p k), match e.kind with
    | .read =>
      Fits ⟨k.keys,48⟩ e ∨ Fits ⟨k.number,8⟩ e ∨ Fits ⟨k.stack,p.stack⟩ e ∨
        (p = .linuxRV ∧ Fits ⟨k.output,16⟩ e)
    | .write => Fits ⟨k.output,16⟩ e
    | .fetch => False

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Key) : Nat :=
  instructionCount p * timing.retireCost env +
    ((fetches p k ++ accessEvents (trace p k)).map (timing.cost env)).sum

structure Machine (p : Profile) where
  State : Type
  Result : Type
  image : List UInt8
  admitted : Load p → State → Prop
  key : Load p → State → Key
  fetched : Load p → State → Result → Prop
  observed : Load p → State → Prop
  iv : State → Vector UInt8 12
  number : State → UInt64
  output : State → Result → Fin 16 → Option (BitVec 8)
  frame : State → Result → Prop
  status : Result → Option Address
  returned : Load p → State → Result → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → m.Result → Prop) : Prop :=
  ∀ load s t, m.admitted load s → m.fetched load s t → P load s t

def Machine.Output (m : Machine p) (s : m.State) (t : m.Result) : Prop :=
  ∀ i, m.output s t i = some ((outputByte (m.iv s) (m.number s) i).toBitVec)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t ∧ m.frame s t
    independence := ∀ load other s t a b, m.admitted load s → m.admitted other t →
      m.fetched load s a → m.fetched other t b → m.iv s = m.iv t → m.number s = m.number t →
      ∀ i, m.output s a i = m.output t b i
    rollback := m.All fun _ s t => m.status t ≠ some 0 → m.frame s t
    commits := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t ∧ m.frame s t
    footprint := m.All fun load s _ => Footprint p (m.key load s)
    abi := m.All m.returned
    execution := (∀ load s, m.admitted load s → ∃ t, m.fetched load s t) ∧
      ∀ key, (trace p key).length = instructionCount p
    trace := (∀ load s, m.admitted load s → m.observed load s) ∧
      ∀ load other s t, m.key load s = m.key other t →
        trace p (m.key load s) = trace p (m.key other t)
    disclosure := m.All fun _ s t => m.status t = some 0 ∧ m.Output s t ∧ m.frame s t
    timing := ∀ timing env load other s t, m.key load s = m.key other t →
      duration timing env p (m.key load s) = duration timing env p (m.key other t)
    interaction := m.All fun load s _ =>
      ∀ e ∈ accessEvents (trace p (m.key load s)), e.kind = .read ∨ e.kind = .write }

end Quic.Nonce.Registered
