import Proofs.Baseline

namespace Quic.Put24.Contract

open Quic.Baseline

inductive Profile where
  | linuxX86 | windowsX86 | macosX86 | linuxArm | windowsArm | macosArm | linuxRV
  deriving DecidableEq

/-- Static linker coordinates, plus the slide supplied by the target loader.
The image coordinates are virtual addresses (PE preferred image base + RVA). -/
structure Load (profile : Profile) where
  linkedEntry : Address
  linkedCall : Address
  slide : Address
  actualEntry : Address
  actualCall : Address
  entryIdentity : actualEntry = linkedEntry + slide
  callIdentity : actualCall = linkedCall + slide
  pageSlide : slide.toNat % (if profile = .macosArm then 16384 else 4096) = 0
  elfFixed : (profile = .linuxArm ∨ profile = .linuxX86 ∨ profile = .linuxRV) → slide = 0
  entryNoWrap : actualEntry.toNat = ((linkedEntry.toNat : Int) + slide.toInt)
  callNoWrap : actualCall.toNat = ((linkedCall.toNat : Int) + slide.toInt)
  displacement : Address
  linkedTarget : linkedCall + displacement = linkedEntry

def LoadPreserved (p : Profile) : Prop :=
  ∀ load : Load p, load.actualCall + load.displacement = load.actualEntry

def Profile.callLength : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | _ => 4

def Profile.steps : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 8
  | .linuxRV => 8
  | _ => 10

def Profile.stack : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 0

def Profile.textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 24
  | .linuxArm | .windowsArm | .macosArm => 32
  | .linuxRV => 28

structure Public where
  entry : Address
  input : Address
  output : Address
  stack : Address
  continuation : Address
  deriving DecidableEq

inductive Access where
  | fetch | read | write
  deriving DecidableEq

structure Event where
  kind : Access
  address : Address
  width : Nat
  deriving DecidableEq

def fetches (p : Profile) (base : Address) : List Event :=
  let sites : List (Nat × Nat) := match p with
    | .linuxX86 | .windowsX86 | .macosX86 =>
      [(0,3),(3,2),(5,3),(8,2),(10,2),(12,3),(15,3),(18,3),(21,2),(23,1)]
    | .linuxArm | .windowsArm | .macosArm =>
      [(0,4),(4,4),(8,4),(12,4),(16,4),(20,4),(24,4),(28,4)]
    | .linuxRV =>
      [(0,4),(2,2),(4,2),(6,2),(8,2),(10,2),(12,2),(14,2),(16,2),
       (18,2),(20,2),(22,2),(24,4)]
  sites.map (fun (offset, width) => ⟨.fetch, base + BitVec.ofNat 64 offset, width⟩)

def dataAccesses (p : Profile) (k : Public) : List Event :=
  let readWidth := match p with
    | .linuxArm | .windowsArm | .macosArm => 4
    | _ => 8
  let accessed := [⟨Access.read, k.input, readWidth⟩, ⟨Access.write, k.output, 1⟩,
    ⟨Access.write, k.output + 1, 1⟩, ⟨Access.write, k.output + 2, 1⟩]
  if p.stack = 8 then accessed ++ [⟨.read, k.stack, 8⟩] else accessed

/-- Each participating invocation borrows an immutable input and has an
exclusive writable output. The external scheduler enforces this condition also
against native code, DMA, callbacks, and physical mapping synonyms. -/
def AllowsConcurrent (a b : Region) (writesA writesB : Bool) : Prop :=
  (writesA = true ∨ writesB = true) → a.Disjoint b

def Fits (region : Region) (e : Event) : Prop :=
  region.base.toNat ≤ e.address.toNat ∧ e.address.toNat + e.width ≤ region.base.toNat + region.size

def Footprint (p : Profile) (key : Public) : Prop :=
  (∀ e ∈ fetches p key.entry, Fits ⟨key.entry, p.textSize⟩ e) ∧
  ∀ e ∈ dataAccesses p key, match e.kind with
    | .read => Fits ⟨key.input, 8⟩ e ∨ Fits ⟨key.stack, p.stack⟩ e
    | .write => Fits ⟨key.output, 3⟩ e
    | .fetch => False

/-- The clock contract applies to the reached classes, including the return.
An external platform establishes a value-independent cost on ordinary RAM
under fixed public machine history. DIT, where used, is set by the environment. -/
structure Timing where
  Environment : Type
  cost : Environment → Event → Nat
  retireCost : Environment → Nat

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (key : Public) : Nat :=
  p.steps * timing.retireCost env +
    ((fetches p key.entry ++ dataAccesses p key).map (timing.cost env)).sum

/-- The function owns no resource or external action. The only supplied
writable capability is the exclusive output lifetime for this invocation. -/
inductive ExternalAction where
  | allocate | release | transfer | suspend | callback | os | publish | acknowledge
  deriving DecidableEq

def NoInteraction (events : List ExternalAction) : Prop := events = []

/-- Registration quantifies over every admitted initial state via these
model-specific propositions. The shared baseline remains the proof type. -/
structure Evidence where
  image : List UInt8
  loading : Prop
  status : Prop
  capacity : Prop
  output : Prop
  independence : Prop
  rollback : Prop
  commits : Prop
  footprint : Prop
  abi : Prop
  execution : Prop
  trace : Prop
  disclosure : Prop
  timing : Prop
  interaction : Prop

def requirements (r : Evidence) : Requirements where
  image := r.image
  referenceStatus := r.status
  sufficientCapacity := r.capacity
  referenceOutput := r.output
  priorContentsIndependent := r.independence
  rollback := r.rollback
  commitPropagation := r.commits
  memoryBounds := r.footprint
  resourceOwnership := r.footprint ∧ r.interaction
  lifetime := r.execution ∧ r.interaction
  noBorrowedPendingAccess := r.interaction
  cancellationSafety := r.interaction
  noDoubleRelease := r.interaction
  transferredObligations := r.interaction
  calleePreconditions := r.interaction
  callingConvention := r.loading ∧ r.abi
  concurrency := r.footprint ∧ r.interaction
  memoryOrdering := r.interaction
  terminationAndBounds := r.execution
  progressAssumptions := r.execution ∧ r.interaction
  confidentialityClassification := r.disclosure
  publicControlAndAddresses := r.trace
  callerConfidentialityObligations := r.trace
  timingModel := r.timing
  permittedDisclosure := r.disclosure
  otherTimingClaims := r.timing
  interactionReference := r.interaction
  effectPaths := r.rollback ∧ r.interaction
  queuedOwnership := r.interaction
  integrationClaims := r.interaction

end Quic.Put24.Contract
