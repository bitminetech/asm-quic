import Proofs.Baseline
import Expected.QuicPTOPeriodUncappedLinked

namespace Quic.PTOPeriodUncapped.Registered

open Linked (Profile)

structure Site where
  offset : Nat
  call : List UInt8
  continuation : List UInt8

/-- Close, idle, loss scheduling (twice), loss firing, key phase. -/
def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x15b, [0xe8, 0xa0, 0xfe, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩,
     ⟨0x39f, [0xe8, 0x5c, 0xfc, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩,
     ⟨0x1584, [0xe8, 0x77, 0xea, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩,
     ⟨0x1604, [0xe8, 0xf7, 0xe9, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩,
     ⟨0x174b, [0xe8, 0xb0, 0xe8, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩,
     ⟨0x87de, [0xe8, 0x1d, 0x78, 0xff, 0xff], [0x48, 0x85, 0xc0]⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x1a0, [0x98, 0xff, 0xff, 0x97], [0x80, 0x01, 0x00, 0xb5]⟩,
     ⟨0x3c8, [0x0e, 0xff, 0xff, 0x97], [0xe0, 0x01, 0x00, 0xb5]⟩,
     ⟨0x1584, [0x9f, 0xfa, 0xff, 0x97], [0x60, 0x00, 0x00, 0xb5]⟩,
     ⟨0x1608, [0x7e, 0xfa, 0xff, 0x97], [0x60, 0x00, 0x00, 0xb5]⟩,
     ⟨0x1758, [0x2a, 0xfa, 0xff, 0x97], [0x60, 0x00, 0x00, 0xb5]⟩,
     ⟨0x8744, [0x2f, 0xde, 0xff, 0x97], [0x80, 0x01, 0x00, 0xb5]⟩]
  | .linuxRV =>
    [⟨0x168, [0xef, 0xf0, 0x9f, 0xe9], [0x0d, 0xe1]⟩,
     ⟨0x354, [0xef, 0xf0, 0xdf, 0xca], [0x63, 0x1e, 0x05, 0x02]⟩,
     ⟨0x12c0, [0xef, 0xe0, 0x1f, 0xd4], [0x19, 0xe1]⟩,
     ⟨0x1322, [0xef, 0xe0, 0xff, 0xcd], [0x19, 0xe1]⟩,
     ⟨0x1414, [0xef, 0xe0, 0xdf, 0xbe], [0x19, 0xe1]⟩,
     ⟨0x7408, [0xef, 0x80, 0x9f, 0xbf], [0x0d, 0xe1]⟩]

def fetchTail : Profile → List UInt8
  | .linuxRV => [0x13, 0x00]
  | _ => []

def steps : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 29
  | _ => 30

def returnSlot : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 8
  | _ => 0

/-- The loader supplies the checked call and its continuation at a common slide.
The leaf starts after the caller has established its ABI frame and arguments. -/
structure Load (p : Profile) where
  linkedEntry : Word
  site : Site
  selected : site ∈ incoming p
  slide : Word
  aligned : slide.toNat % Linked.pageSize p = 0
  fixedELF : Linked.fixed p = true → slide = 0
  noWrap : linkedEntry.toNat + site.offset + (site.call ++ site.continuation).length ≤ 2^64
  loadedNoWrap : (linkedEntry + slide).toNat + site.offset +
    (site.call ++ site.continuation).length ≤ 2^64

def Load.base {p} (load : Load p) : Word := load.linkedEntry + load.slide
def Load.callPC {p} (load : Load p) : Word := load.base + BitVec.ofNat 64 load.site.offset
def Load.returnPC {p} (load : Load p) : Word := load.callPC + Linked.callLength p
def Load.target {p} (load : Load p) : Word := load.callPC - BitVec.ofNat 64 load.site.offset

def LoadedCall {p} (load : Load p) (readByte : Word → BitVec 8) (out : Word) : Prop :=
  apart load.callPC (load.site.call ++ load.site.continuation).length out 8 ∧
  ∀ i (hi : i < (load.site.call ++ load.site.continuation).length),
    readByte (load.callPC + BitVec.ofNat 64 i) = (load.site.call ++ load.site.continuation)[i].toBitVec

/-- Ordinary RAM and the OS enforce read/write permissions and physical separation.
Calls may share borrowed read-only regions. Their output regions are exclusive. -/
structure AccessPolicy (args : Arguments) (stack : Option Word) where
  bytesRead : Word → Prop
  bytesWritten : Word → Prop
  spaceReadable : ∀ i, i < 8 → bytesRead (args.space + BitVec.ofNat 64 i)
  connectionReadable : ∀ offset ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    ∀ i, i < 8 → bytesRead (args.conn + offset + BitVec.ofNat 64 i)
  returnReadable : ∀ sp, stack = some sp → ∀ i, i < 8 → bytesRead (sp + BitVec.ofNat 64 i)
  ownsOutput : ∀ i, i < 8 → bytesWritten (args.out + BitVec.ofNat 64 i)

def Allowed (args : Arguments) (stack : Option Word) (e : Event) : Prop :=
  permittedAccess args e ∨ ∃ sp, stack = some sp ∧ e.2 = (some (sp, 8), none)

def Within (policy : AccessPolicy args stack) (e : Event) : Prop :=
  (∀ a, e.2.1 = some a → ∀ i, i < a.2 → policy.bytesRead (a.1 + BitVec.ofNat 64 i)) ∧
  (∀ a, e.2.2 = some a → ∀ i, i < a.2 → policy.bytesWritten (a.1 + BitVec.ofNat 64 i))

structure Public where
  load : Word
  continuation : Word
  args : Arguments
  values : PublicWords
  returnAddressSlot : Option Word
  deriving DecidableEq

def cost (retireCost : Nat) (eventCost : Event → Nat) (trace : List Event) : Nat :=
  retireCost * trace.length + (trace.map eventCost).sum

/-- The restricted leaf execution vocabulary has retired instructions with synchronous
ordinary-RAM data observations. Resource and OS action sequences are empty. -/
inductive ExternalAction where
  | call | allocate | release | transfer | suspend | callback | os | publish | acknowledge

def externalActions (_ : List Event) : List ExternalAction := []

structure Target (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  publicView : State → Public
  entry : Load p → State → Prop
  trace : State → List Event
  fetched : State → List Event → State → Prop
  memory : State → Memory
  status : State → Word
  referenceMemory : State → Memory
  returned : State → State → Prop
  pc : State → Word

def Executes (m : Target p) (P : Load p → m.State → m.State → Prop) : Prop :=
  ∀ load s t, m.entry load s → m.fetched s (m.trace s) t →
    m.memory t = m.referenceMemory s → m.returned s t → P load s t

def referenceStatus (m : Target p) : Prop :=
  Executes m fun _ s t => m.status t = (result (m.publicView s).values).1

def aborts (m : Target p) : Prop :=
  Executes m fun _ s t => m.status t ≠ 0 → m.memory t = m.memory s

def noEffects (m : Target p) : Prop :=
  ∀ s, externalActions (m.trace s) = []

def publicTrace (m : Target p) : Prop :=
  ∀ s t, m.publicView s = m.publicView t → m.trace s = m.trace t

def publicCost (m : Target p) : Prop :=
  ∀ s t, m.publicView s = m.publicView t → ∀ retireCost eventCost,
    cost retireCost eventCost (m.trace s) = cost retireCost eventCost (m.trace t)

def requirements (p : Profile) (m : Target p) : Quic.Baseline.Requirements where
  image := m.image ++ fetchTail p
  referenceStatus := referenceStatus m
  sufficientCapacity := Executes m fun _ s t =>
    ((result (m.publicView s).values).2.isSome → m.status t = 0) ∧
    (m.status t = 0 ∨ m.status t = 2)
  referenceOutput := ∀ load s, m.entry load s → ∃ t,
    m.fetched s (m.trace s) t ∧ m.memory t = m.referenceMemory s ∧ m.returned s t
  priorContentsIndependent := publicTrace m
  rollback := aborts m
  commitPropagation := aborts m ∧ noEffects m
  memoryBounds := ∀ s e, e ∈ m.trace s →
    Allowed (m.publicView s).args (m.publicView s).returnAddressSlot e ∧
    ∀ policy : AccessPolicy (m.publicView s).args (m.publicView s).returnAddressSlot, Within policy e
  resourceOwnership := noEffects m
  lifetime := noEffects m
  noBorrowedPendingAccess := noEffects m
  cancellationSafety := noEffects m
  noDoubleRelease := noEffects m
  transferredObligations := noEffects m
  calleePreconditions := noEffects m
  callingConvention := (∀ load : Load p, load.target = load.base) ∧
    Executes m (fun load _ t => m.pc t = load.returnPC)
  concurrency := ∀ s e, e ∈ m.trace s → ∀ a, e.2.2 = some a → a = ((m.publicView s).args.out, 8)
  memoryOrdering := noEffects m
  terminationAndBounds := ∀ load s, m.entry load s → ∃ t,
    m.fetched s (m.trace s) t ∧ m.returned s t ∧ (m.trace s).length ≤ steps p
  progressAssumptions := noEffects m
  confidentialityClassification := publicTrace m
  publicControlAndAddresses := publicTrace m
  callerConfidentialityObligations := publicTrace m
  timingModel := publicCost m
  permittedDisclosure := referenceStatus m ∧ publicTrace m
  otherTimingClaims := publicCost m
  interactionReference := noEffects m
  effectPaths := aborts m ∧ noEffects m
  queuedOwnership := noEffects m
  integrationClaims := noEffects m

end Quic.PTOPeriodUncapped.Registered
