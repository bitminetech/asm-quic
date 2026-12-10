import Expected.QuicPut24Contract
import Reference.QuicPNDecode

namespace Quic.PNDecode.Registered

open Quic.Baseline Quic.Put24.Contract

abbrev TraceEvent := Address × Option (Address × Nat) × Option (Address × Nat)

structure Input where
  truncated : Address
  bits : Address
  largest : Address

def Input.result (x : Input) : Result := decode x.truncated x.bits x.largest

def Input.word (x : Input) : Address :=
  match x.result with
  | .ok n => BitVec.ofNat 64 n
  | _ => 0

structure Public where
  entry : Address
  truncated : Address
  bits : Address
  largest : Address
  output : Address
  stack : Address
  continuation : Address

def linkedEntry : Profile → Address
  | .linuxX86 => 0x238510
  | .windowsX86 => 0x140013e50
  | .macosX86 => 0x100009b60
  | .linuxArm => 0x2486c0
  | .windowsArm => 0x140012290
  | .macosArm => 0x1000093a0
  | .linuxRV => 0x4e650

structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x43d, [0xe8, 0xbe, 0xfb, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x450, [0xec, 0xfe, 0xff, 0x97], [0x80, 0x07, 0x00, 0xb5]⟩]
  | .linuxRV => [⟨0x45c, [0xef, 0xf0, 0x5f, 0xba], [0x71, 0xe9]⟩]

def continuationLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 3
  | .linuxRV => 2
  | _ => 4

def callExtent (p : Profile) : Nat := p.callLength + continuationLength p

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.displacement = -BitVec.ofNat 64 site.offset ∧
      ∀ i (hi : i < (site.call ++ site.continuation).length),
        byte (load.actualCall + BitVec.ofNat 64 i) = (site.call ++ site.continuation)[i].toBitVec

def imageSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 | .linuxRV => 182
  | _ => 176

def terminalPadding : Profile → List UInt8
  | .linuxRV => [0x13, 0]
  | _ => []

def fetchExtent (p : Profile) : Nat := imageSize p + (terminalPadding p).length

def retireSites : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0, 3, 6, 9, 12, 16, 26, 32, 35, 38, 41,
    44, 47, 49, 52, 55, 57, 61, 63, 69, 72,
    75, 78, 80, 83, 86, 89, 92, 96, 99, 102,
    106, 110, 113, 116, 120, 123, 126, 129, 132, 136,
    139, 142, 145, 150, 155, 158, 160, 165, 168, 170,
    172, 176, 179, 181]
  | .linuxRV => [0, 2, 4, 6, 10, 12, 16, 18, 20, 22,
    26, 30, 32, 36, 40, 44, 48, 52, 54, 58,
    62, 66, 70, 74, 78, 82, 86, 90, 94, 98,
    102, 106, 110, 114, 118, 120, 124, 128, 132, 136,
    140, 144, 148, 152, 156, 160, 164, 168, 172, 176,
    180]
  | _ => (List.range 44).map (4 * ·)

def fetchSites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 => [(0,3), (3,3), (6,3), (9,3), (12,4), (16,10), (26,6), (32,3), (35,3), (38,3), (41,3),
    (44,3), (47,2), (49,3), (52,3), (55,2), (57,4), (61,2), (63,6), (69,3), (72,3),
    (75,3), (78,2), (80,3), (83,3), (86,3), (89,3), (92,4), (96,3), (99,3), (102,4),
    (106,4), (110,3), (113,3), (116,4), (120,3), (123,3), (126,3), (129,3), (132,4), (136,3),
    (139,3), (142,3), (145,5), (150,5), (155,3), (158,2), (160,5), (165,3), (168,2), (170,2),
    (172,4), (176,3), (179,2), (181,1)]
  | .linuxRV => [(0,4), (2,2), (4,4), (6,2), (8,2), (10,2), (12,4), (16,4), (18,2), (20,4),
    (22,2), (24,2), (26,2), (28,2), (30,2), (32,4), (36,4), (40,4), (44,4), (48,4),
    (52,4), (54,2), (56,2), (58,2), (60,2), (62,2), (64,2), (66,2), (68,2), (70,2),
    (72,2), (74,2), (76,2), (78,2), (80,2), (82,2), (84,2), (86,2), (88,2), (90,2),
    (92,2), (94,2), (96,2), (98,2), (100,2), (102,2), (104,2), (106,2), (108,2), (110,2),
    (112,2), (114,2), (116,2), (118,2), (120,4), (124,4), (128,4), (132,4), (136,4), (140,4),
    (144,4), (148,4), (152,4), (156,4), (160,4), (164,4), (168,4), (172,4), (176,4), (180,4)]
  | p => (retireSites p).map fun off => (off, 4)

def inputSites : Profile → Nat × Nat × Nat
  | .linuxX86 | .windowsX86 | .macosX86 => (3, 6, 9)
  | .linuxRV => (0, 2, 4)
  | _ => (0, 4, 8)

def outputSite : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 168
  | _ => 176

def trace (p : Profile) (k : Public) : List TraceEvent :=
  let (truncated, bits, largest) := inputSites p
  (retireSites p).map fun off =>
    (k.entry + BitVec.ofNat 64 off,
      if off = truncated then some (k.truncated, 8)
      else if off = bits then some (k.bits, 8)
      else if off = largest then some (k.largest, 8)
      else if p.stack = 8 ∧ off = 181 then some (k.stack, 8)
      else none,
      if off = outputSite p then some (k.output, 8) else none)

def fetches (p : Profile) (k : Public) : List Event :=
  (fetchSites p).map fun (off, width) => ⟨.fetch, k.entry + BitVec.ofNat 64 off, width⟩

def dataAccesses (steps : List TraceEvent) : List Event :=
  steps.flatMap fun (_, read, write) =>
    (read.toList.map fun (address, width) => ⟨.read, address, width⟩) ++
    (write.toList.map fun (address, width) => ⟨.write, address, width⟩)

def Footprint (p : Profile) (k : Public) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, fetchExtent p⟩ e) ∧
  (∀ e ∈ dataAccesses (trace p k), match e.kind with
    | .read => Fits ⟨k.truncated, 8⟩ e ∨ Fits ⟨k.bits, 8⟩ e ∨
      Fits ⟨k.largest, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Public) : Nat :=
  (retireSites p).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses (trace p k)).map (timing.cost env)).sum

/-- The three input words and prior result bytes are confidential. The call
discloses its status and the defined result word through the ABI, together with
its fixed schedule at public addresses. The caller owns the four word buffers. -/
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
    status := m.All fun _ s t => m.status t = some (m.input s).result.status
    capacity := m.All fun _ _ t => m.status t ≠ some 1
    output := m.All fun _ s t => m.Output s t ∧
      ∀ n, (m.input s).result = .ok n → n < 2 ^ 62
    independence := m.Independent
    rollback := m.All fun _ s t => m.status t ≠ some 0 →
      m.memory t = m.store s 0 ∧ m.frame s t
    commits := m.All fun _ s t => m.frame s t
    footprint := m.All fun load s _ => Footprint p (m.publicKey load s)
    abi := m.All m.returned
    execution := m.Execution
    trace := m.Trace
    disclosure := m.All fun _ s t =>
      m.status t = some (m.input s).result.status ∧ m.Output s t
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ =>
      ∀ e ∈ dataAccesses (trace p (m.publicKey load s)), e.kind = .read ∨ e.kind = .write }

end Quic.PNDecode.Registered
