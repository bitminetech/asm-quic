import Expected.QuicConnFindImages
import Reference.QuicConnFind

namespace Quic.ConnFind.Registered

open Quic.Baseline Quic.Put24.Contract

structure Inputs where
  length : Word
  cid : Word
  table : Word
  count : Word
  slotAt : Nat → Slot

def cidBytes (word : Word) : ConnectionId :=
  Vector.ofFn fun i => UInt8.ofBitVec ((word >>> (8 * i.val)).setWidth 8)

def Inputs.index (input : Inputs) : Nat := ConnFind.index (cidBytes input.cid)
def Inputs.slot (input : Inputs) : Slot := input.slotAt input.index
def Inputs.offset (input : Inputs) : Word :=
  BitVec.ofNat 64 (ConnAt.slotOffset input.table.toNat input.index)

def Inputs.answer (input : Inputs) : Word :=
  (ConnFind.result input.table.toNat input.count.toNat input.slotAt
    input.length (cidBytes input.cid)).2

structure Public where
  entry : Word
  cid : Word
  length : Word
  node : Word
  output : Word
  stack : Word
  continuation : Word
  size : Nat
  lengthValue : Word
  indexValue : Nat
  count : Nat
  offset : Word
  used : Bool
  equal : Bool
  done : Bool

def publicView (entry cid length node output stack continuation : Word) (size : Nat)
    (input : Inputs) : Public :=
  ⟨entry, cid, length, node, output, stack, continuation, size, input.length,
    input.index, input.count.toNat, input.offset, input.slot.used != 0,
    decide (input.slot.id = cidBytes input.cid), input.slot.state == doneState⟩

def fetchExtent (p : Profile) : Nat :=
  (image p).length + if p = .linuxRV then 2 else 0

/-- The fixed header and complete table occupy caller-owned readable bytes.
Connection contents have no logical restriction relevant to lookup. -/
structure Layout (p : Profile) (k : Public) : Prop where
  cidAligned : k.cid.toNat % 8 = 0
  nodeAligned : k.node.toNat % 8 = 0
  lengthAligned : k.length.toNat % 8 = 0
  outputAligned : k.output.toNat % 8 = 0
  lengthExtent : (Region.mk k.length 8).Valid
  cidExtent : k.lengthValue = 8 → (Region.mk k.cid 8).Valid
  nodeExtent : (Region.mk k.node k.size).Valid
  outputExtent : (Region.mk k.output 8).Valid
  codeExtent : (Region.mk k.entry (fetchExtent p)).Valid
  stackExtent : (Region.mk k.stack p.stack).Valid
  headerFits : ConnAt.tableOffset ≤ k.size
  tableFits : ConnAt.tableOffset + k.count * ConnAt.stride ≤ k.size
  countBounded : k.count < 65536
  outputNode : (Region.mk k.output 8).Disjoint ⟨k.node, k.size⟩
  outputLength : (Region.mk k.output 8).Disjoint ⟨k.length, 8⟩
  outputCid : k.lengthValue = 8 → (Region.mk k.output 8).Disjoint ⟨k.cid, 8⟩
  outputCode : (Region.mk k.output 8).Disjoint ⟨k.entry, fetchExtent p⟩
  outputStack : (Region.mk k.output 8).Disjoint ⟨k.stack, p.stack⟩

def LinkedCall (p : Profile) (load : Load p) (byte : Word → BitVec 8)
    (executable : Word → Nat → Prop) (output : Word) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p,
      load.linkedCall = linkedEntry p + BitVec.ofInt 64 site.displacement ∧
      load.displacement = -BitVec.ofInt 64 site.displacement ∧
      let bytes := site.setup ++ site.call ++ site.continuation
      let base := load.actualCall - BitVec.ofNat 64 site.setup.length
      (Region.mk base bytes.length).Valid ∧ executable base bytes.length ∧
      (Region.mk output 8).Disjoint ⟨base, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (base + BitVec.ofNat 64 i) = bytes[i].toBitVec

structure Path where
  lengthFail : Nat
  indexFail : Nat
  unused : Nat
  different : Nat
  done : Nat
  miss : Nat
  store : Nat

def path : Profile → Path
  | .linuxX86 | .macosX86 | .windowsX86 => ⟨4,20,45,51,58,62,64⟩
  | .linuxArm | .macosArm | .windowsArm => ⟨8,28,52,64,76,84,88⟩
  | .linuxRV => ⟨4,24,52,116,126,132,134⟩

def missAt (p : Profile) (k : Public) : Option Nat :=
  let b := path p
  if k.lengthValue ≠ 8 then some b.lengthFail
  else if k.indexValue ≥ k.count then some b.indexFail
  else if !k.used then some b.unused
  else if !k.equal then some b.different
  else if k.done then some b.done
  else none

def reached (p : Profile) (k : Public) : List (Nat × Nat) :=
  let b := path p
  (sites p).filter fun (offset, _) =>
    match missAt p k with
    | none => offset != b.miss
    | some stop => offset ≤ stop || offset ≥ b.miss

abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def data (p : Profile) (k : Public) (pc : Nat) :
    Option (Word × Nat) × Option (Word × Nat) :=
  let read := fun addr width => (some (addr, width), none)
  let write := fun addr width => (none, some (addr, width))
  let slot := k.node + k.offset
  let empty := (none, none)
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match pc with
    | 0 => read k.length 8
    | 6 => read k.cid 8
    | 13 => read (k.node + 920) 8
    | 29 => read (k.node + 912) 8
    | 40 => read (slot + 4) 4
    | 47 => read (slot + 96) 8
    | 53 => read (slot + 8) 8
    | 64 => write k.output 8
    | 69 => read k.stack 8
    | _ => empty
  | .linuxArm | .windowsArm | .macosArm =>
    match pc with
    | 0 => read k.length 8
    | 12 => read k.cid 8
    | 20 => read (k.node + 920) 8
    | 32 => read (k.node + 912) 8
    | 48 => read (slot + 4) 4
    | 56 => read (slot + 96) 8
    | 68 => read (slot + 8) 8
    | 88 => write k.output 8
    | _ => empty
  | .linuxRV =>
    match pc with
    | 0 => read k.length 8
    | 8 => read k.cid 1
    | 12 => read (k.cid + 1) 1
    | 20 => read (k.node + 920) 8
    | 28 => read (k.node + 912) 8
    | 48 => read (slot + 4) 4
    | 54 => read (k.cid + 7) 1
    | 58 => read (k.cid + 6) 1
    | 68 => read (k.cid + 5) 1
    | 78 => read (k.cid + 4) 1
    | 88 => read (k.cid + 3) 1
    | 98 => read (k.cid + 2) 1
    | 112 => read (slot + 96) 8
    | 120 => read (slot + 8) 8
    | 134 => write k.output 8
    | _ => empty

def trace (p : Profile) (k : Public) : List TraceEvent :=
  (reached p k).map fun (off, _) => (k.entry + BitVec.ofNat 64 off, data p k off)

def accesses (readWrite : Option (Word × Nat) × Option (Word × Nat)) : List Event :=
  (readWrite.1.toList.map fun (a, n) => ⟨.read, a, n⟩) ++
  (readWrite.2.toList.map fun (a, n) => ⟨.write, a, n⟩)

def fetches (p : Profile) (k : Public) (offset width : Nat) : List Event :=
  let pc := k.entry + BitVec.ofNat 64 offset
  if p = .linuxRV then
    if pc.toNat % 4 = 0 then [⟨.fetch, pc, 4⟩]
    else if width = 2 then [⟨.fetch, pc, 2⟩]
    else [⟨.fetch, pc, 2⟩, ⟨.fetch, pc + 2, 2⟩]
  else [⟨.fetch, pc, width⟩]

inductive Observation where
  | access (event : Event)
  | retire (pc : Word)

def observations (p : Profile) (k : Public) : List Observation :=
  (reached p k).flatMap fun (off, width) =>
    ((fetches p k off width ++ accesses (data p k off)).map Observation.access) ++
      [Observation.retire (k.entry + BitVec.ofNat 64 off)]

def timed (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) :=
  (observations p k).map fun event => (event, match event with
    | .access access => timing.cost env access
    | .retire _ => timing.retireCost env)

def Footprint (p : Profile) (k : Public) : Prop :=
  ∀ e, Observation.access e ∈ observations p k → match e.kind with
    | .fetch => Fits ⟨k.entry, fetchExtent p⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .read => Fits ⟨k.length, 8⟩ e ∨
      (k.lengthValue = 8 ∧ Fits ⟨k.cid, 8⟩ e) ∨
      Fits ⟨k.node, k.size⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  fetched : Load p → State → List TraceEvent → State → Prop
  input : State → Inputs
  memory : State → Memory
  writeOutput : State → Word → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  frame : State → State → Prop
  status : State → Option Word
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : Load p → m.State → List TraceEvent → m.State → Prop) : Prop :=
  ∀ load s events t, m.admitted load s → m.fetched load s events t → P load s events t

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  let word := (m.input s).answer
  m.memory t = m.writeOutput s word ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some ((word >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    m.All fun _ _ events _ => events.length ≤ (sites p).length

def Machine.Trace (m : Machine p) : Prop :=
  m.All fun load s events _ => events = trace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := image p
    loading := LoadPreserved p
    status := m.All fun _ _ _ t => m.status t = some 0
    capacity := m.All fun _ _ _ t => m.status t ≠ some 1
    output := m.All fun _ s _ t => m.Output s t
    independence := m.All fun _ s _ t => ∀ input, m.input s = input →
      ∀ i, i < 8 → m.outputBytes s t i = some ((input.answer >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ s _ t => m.status t = some 0 ∧ m.Output s t
    footprint := m.All fun load s _ _ => Footprint p (m.publicKey load s)
    abi := m.All fun load s _ t => m.returned load s t
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      trace p (m.publicKey load s) = trace p (m.publicKey load other)
    disclosure := m.All fun _ s _ t => m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      timed timing env p (m.publicKey load s) = timed timing env p (m.publicKey load other)
    interaction := m.All fun load s _ _ =>
      ∀ e ∈ (reached p (m.publicKey load s)).flatMap
        (fun (off, _) => accesses (data p (m.publicKey load s) off)),
        e.kind = .read ∨ e.kind = .write }

end Quic.ConnFind.Registered
