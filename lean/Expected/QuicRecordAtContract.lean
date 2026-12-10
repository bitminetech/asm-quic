import Expected.QuicPut24Contract
import Expected.QuicRecordAtLayout

namespace Quic.RecordAt.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

/-- The canonical logical 32-byte input in field order. -/
structure Input where
  ringBase : Address
  capacity : Address
  head : Address
  index : Address

def Input.word (x : Input) : Address :=
  (offset (.ofBitVec x.ringBase) (.ofBitVec x.head) (.ofBitVec x.capacity) (.ofBitVec x.index)).toBitVec

/-- The external caller establishes whether this lookup is in a scan or in
the already-reserved append slot. Count and reservation are caller state. -/
inductive Position (x : Input) : Prop where
  | scan (count : Nat) (inside : x.index.toNat < count) (bounded : count ≤ x.capacity.toNat)
  | reservedAppend (count : Nat) (next : x.index.toNat = count) (room : count < x.capacity.toNat)

structure Public where
  entry : Address
  input : Address
  index : Address
  output : Address
  stack : Address
  continuation : Address

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23f160
  | .windowsX86 => 0x14001aaa0
  | .macosX86 => 0x1000107b0
  | .linuxArm => 0x24ee80
  | .windowsArm => 0x140018a50
  | .macosArm => 0x10000fb60
  | .linuxRV => 0x53d30

structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x6e,   le 5 0xffffff8de8, le 5 0x2824448b48⟩,
     ⟨0x24e,  le 5 0xfffffdade8, le 5 0x2824448b48⟩,
     ⟨0x2d2,  le 5 0xfffffd29e8, le 5 0x2824448b48⟩,
     ⟨0x5c2,  le 5 0xfffffa39e8, le 5 0x4824448b48⟩,
     ⟨0x8e1,  le 5 0xfffff71ae8, le 5 0x2824448b48⟩,
     ⟨0xd44,  le 5 0xfffff2b7e8, le 5 0x2824448b48⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x78,   le 4 0x97ffffe2, le 4 0xf94037e0⟩,
     ⟨0x238,  le 4 0x97ffff72, le 4 0xf94037e0⟩,
     ⟨0x2d4,  le 4 0x97ffff4b, le 4 0xf94037e0⟩,
     ⟨0x628,  le 4 0x97fffe76, le 4 0xf94047e0⟩,
     ⟨0x8cc,  le 4 0x97fffdcd, le 4 0xf94037e0⟩,
     ⟨0xdb4,  le 4 0x97fffc93, le 4 0xf94037e0⟩]
  | .linuxRV =>
    [⟨0x68,   le 4 0xf99ff0ef, le 2 0x7566⟩,
     ⟨0x242,  le 4 0xdbfff0ef, le 2 0x7566⟩,
     ⟨0x2e6,  le 4 0xd1bff0ef, le 2 0x7566⟩,
     ⟨0x5e2,  le 4 0xa1fff0ef, le 2 0x656a⟩,
     ⟨0x84a,  le 4 0xfb6ff0ef, le 2 0x7566⟩,
     ⟨0xc42,  le 4 0xbbeff0ef, le 2 0x7566⟩]

def continuationLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | .linuxRV => 2
  | _ => 4

def callExtent (p : Profile) : Nat := p.callLength + continuationLength p

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      ∀ i (h : i < (site.call ++ site.continuation).length),
        byte (load.actualCall + BitVec.ofNat 64 i) = (site.call ++ site.continuation)[i].toBitVec

def imageSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 41
  | .linuxRV => 42
  | _ => 48

def fetchExtent (p : Profile) : Nat := if p = .linuxRV then 44 else imageSize p

def retireSites : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0,7,10,13,20,24,28,35,38,40]
  | .linuxRV => [0,4,8,10,12,16,20,22,26,28,30,34,36,38,40]
  | _ => [0,4,8,12,16,20,24,28,32,36,40,44]

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(0,7),(7,3),(10,3),(13,7),(20,4),(24,4),(28,7),(35,3),(38,2),(40,1)]
  | .linuxRV => [(0,4),(4,4),(8,4),(10,2),(12,4),(16,4),(20,4),(22,2),(24,2),(26,2),
    (28,4),(30,2),(32,2),(34,2),(36,4),(38,2),(40,4)]
  | p => (retireSites p).map fun off => (off,4)

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let step (off : Nat) (read write : Option (Address × Nat)) : TraceEvent :=
    (k.entry + BitVec.ofNat 64 off, read, write)
  let idle := fun off => step off none none
  let read := fun off a => step off (some (a,8)) none
  let write := fun off => step off none (some (k.output,8))
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [read 0 (k.input + 0x8a0), read 7 k.index, idle 10, read 13 (k.input + 0x898),
      idle 20, idle 24, read 28 (k.input + 0x890), write 35, idle 38, read 40 k.stack]
  | .linuxRV =>
    [idle 0, read 4 (k.input + 0x8a0), read 8 k.index, idle 10, read 12 (k.input + 0x898),
      idle 16, idle 20, idle 22, idle 26, idle 28, read 30 (k.input + 0x890),
      idle 34, write 36, idle 38, idle 40]
  | _ =>
    [read 0 (k.input + 0x8a0), read 4 k.index, idle 8, read 12 (k.input + 0x898),
      idle 16, idle 20, idle 24, read 28 (k.input + 0x890), idle 32, write 36, idle 40, idle 44]

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.input, 2216⟩ e ∨ Fits ⟨k.index, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (trace p k).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

/-- The four logical 64-bit inputs occupy three connection fields and an
independent index word. Only the fixed trace, status and computed offset are
disclosed. The output word is the exclusive writable borrow for the call. -/
structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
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

def Machine.word (m : Machine p) (s : m.State) : Address := (m.input s).word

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
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

end Quic.RecordAt.Registered
