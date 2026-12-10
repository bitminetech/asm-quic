import Expected.QuicPut24Contract
import Requirements.QuicMaskHeader

namespace Quic.MaskHeader.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Input where
  window : Address
  width : Address
  mask : Address

def Input.word (x : Input) : Address := referenceWord x.window x.width x.mask

structure Public where
  entry : Address
  window : Address
  width : Address
  mask : Address
  stack : Address
  continuation : Address

def linkedEntry : Profile → Address
  | .linuxX86 => 0x2385d0
  | .windowsX86 => 0x140013f10
  | .macosX86 => 0x100009c20
  | .linuxArm => 0x248770
  | .windowsArm => 0x140012340
  | .macosArm => 0x100009450
  | .linuxRV => 0x4e710

structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x1aa, [0xe8, 0x51, 0xfe, 0xff, 0xff], [0x4c, 0x8b, 0x5c, 0x24, 0x08]⟩,
     ⟨0x2b0, [0xe8, 0x4b, 0xfd, 0xff, 0xff], [0x4c, 0x8b, 0x5c, 0x24, 0x08]⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x19c, [0x99, 0xff, 0xff, 0x97], [0x09, 0xa3, 0x34, 0x91]⟩,
     ⟨0x2bc, [0x51, 0xff, 0xff, 0x97], [0x09, 0xa3, 0x34, 0x91]⟩]
  | .linuxRV =>
    [⟨0x196, [0xef, 0xf0, 0xbf, 0xe6], [0x85, 0x62]⟩,
     ⟨0x2ce, [0xef, 0xf0, 0x3f, 0xd3], [0x85, 0x62]⟩]

def continuationLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | .linuxRV => 2
  | _ => 4

def callExtent (p : Profile) : Nat := p.callLength + continuationLength p

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.displacement = -BitVec.ofNat 64 site.offset ∧
      ∀ i (hi : i < (site.call ++ site.continuation).length),
        byte (load.actualCall + BitVec.ofNat 64 i) = (site.call ++ site.continuation)[i].toBitVec

def fetchExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 55
  | .linuxRV => 56
  | _ => 68

def retireSites : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0, 3, 6, 9, 14, 17, 21, 25, 28, 32, 36, 40, 43, 46, 49, 52, 54]
  | .linuxRV => [0, 4, 8, 10, 12, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 54]
  | _ => (List.range 17).map (4 * ·)

/-- At a four-byte-aligned RV entry, the terminal compressed return is
halfword-aligned and fetches only bytes 54 and 55. -/
def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,3), (3,3), (6,3), (9,5), (14,3), (17,4), (21,4), (25,3), (28,4),
     (32,4), (36,4), (40,3), (43,3), (46,3), (49,3), (52,2), (54,1)]
  | .linuxRV =>
    [(0,4), (4,4), (8,4), (10,2), (12,4), (16,4), (18,2), (20,4),
     (24,4), (28,4), (32,4), (36,4), (40,4), (44,4), (48,4), (52,4), (54,2)]
  | p => (retireSites p).map fun off => (off, 4)

def inputSites : Profile → Nat × Nat × Nat
  | .linuxX86 | .windowsX86 | .macosX86 => (0, 3, 43)
  | .linuxRV => (0, 4, 36)
  | _ => (0, 4, 44)

def outputSite : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 56
  | .linuxRV => 48
  | _ => 49

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let (window, width, mask) := inputSites p
  (retireSites p).map fun off =>
    (k.entry + BitVec.ofNat 64 off,
      if off = window then some (k.window, 8)
      else if off = width then some (k.width, 8)
      else if off = mask then some (k.mask, 8)
      else if p.stack = 8 ∧ off = 54 then some (k.stack, 8)
      else none,
      if off = outputSite p then some (k.window, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.window, 8⟩ e ∨ Fits ⟨k.width, 8⟩ e ∨
      Fits ⟨k.mask, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.window, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (retireSites p).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

/-- The staged window, all eight width bytes, and mask word are confidential. The
caller owns the three buffers and receives the entire reference word in place.
The return status and address schedule are public. -/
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

def Machine.Output (m : Machine p) (s t : m.State) : Prop :=
  m.memory t = m.store s (m.input s).word ∧ m.frame s t ∧
    ∀ i, i < 8 → m.outputBytes s t i = some (((m.input s).word >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (trace p (m.publicKey load s)) t) ∧
    ∀ load s events t, m.admitted load s → m.fetched load s events t → events.length = (retireSites p).length

def Machine.Trace (m : Machine p) : Prop :=
  (∀ load s events t, m.admitted load s → m.fetched load s events t → events = trace p (m.publicKey load s)) ∧
    ∀ load s a other b es fs, m.admitted load s → m.admitted load other →
      m.fetched load s es a → m.fetched load other fs b →
      m.publicKey load s = m.publicKey load other → es = fs

def Machine.Independent (m : Machine p) : Prop :=
  ∀ load s a other b es fs, m.admitted load s → m.admitted load other →
    m.fetched load s es a → m.fetched load other fs b → m.input s = m.input other →
    m.status a = m.status b ∧ ∀ i, i < 8 → m.outputBytes s a i = m.outputBytes other b i

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ t => m.status t = some 0
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t
    independence := m.Independent
    rollback := m.All fun _ s t => m.status t ≠ some 0 →
      m.memory t = m.memory s ∧ m.frame s t
    commits := m.All fun _ s t => m.frame s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace
    disclosure := m.All fun _ s t =>
      m.status t = some 0 ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

end Quic.MaskHeader.Registered
