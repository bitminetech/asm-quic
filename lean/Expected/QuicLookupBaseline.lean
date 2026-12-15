import Expected.QuicLookupLayout
import Expected.QuicSetLossTimerRFCPath

namespace Quic.Lookup
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Inputs Pointers Obs Machine Agrees Entered)
open Quic.SetLossTimer.RFC9002 (First)

def limit (p : Profile) (k : TableKind) :=
  (Linked.offsets p k).length + (Slot.Registered.retireSites p).length

/-- The wrapper passes a stride in its own frame. The parent and child
    views need only agree on the public projection of the selected slot. -/
def Nested {p k} (child : Machine p) (d : Data p k) (es : List Obs) :=
  ∃ s t, Entered child d.ch k d.b.size s ∧ child.ptr s = d.b.ptrs p k ∧
    Agrees d.v (child.values s) ∧ child.runs d.ch s es t

structure Model (p : Profile) (k : TableKind) where
  State : Type
  Call : Type
  data : Call → Data p k
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  status : State → Option Address
  output : Call → State → Nat → Option (BitVec 8)
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : Machine p
  trace : Buffers → List Obs → List Obs
  checked : Call → State → List Obs → Prop

variable {p : Profile} {k : TableKind} (m : Model p k)

def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t

def Gives (c : m.Call) (t : m.State) :=
  m.status t = some 0 ∧ ∀ i, i < 8 → m.output c t i =
    some (((m.data c).v.answer >>> (8*i)).setWidth 8)

structure Witness (c : m.Call) (t : m.State) (es : List Obs) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  trace : ∃ xs, Nested m.child (m.data c) xs ∧ es = m.trace (m.data c).b xs
  bound : es.length ≤ limit p k
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → False

def Public (a b : Data p k) := a.b = b.b ∧ a.ch = b.ch ∧ Agrees a.v b.v
def Independent := ∀ c d, Public (m.data c) (m.data d) → ∀ t u,
  Returned m c t → Returned m d u →
  m.status t = m.status u ∧ ∀ i, i < 8 → m.output c t i = m.output d u i
def Observation {α : Type} (project : List Obs → α) := ∀ c d,
  Public (m.data c) (m.data d) → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := Linked.image p k
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m ∧ Slot.AddressExpected
  priorContentsIndependent := Independent m
  rollback := Rollback m
  commitPropagation := Results m ∧ Every m
  memoryBounds := Every m
  resourceOwnership := Results m ∧ Every m
  lifetime := Every m
  noBorrowedPendingAccess := Every m
  cancellationSafety := Every m
  noDoubleRelease := Results m ∧ Every m
  transferredObligations := Results m ∧ Every m
  calleePreconditions := Linked.Registered p k ∧ Equal (Slot.Registered.requirements m.child) ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Observation m id
  publicControlAndAddresses := Observation m id
  callerConfidentialityObligations := Observation m id
  timingModel := ∀ cost : Obs → Nat, Observation m (fun es => (es.map cost).sum)
  permittedDisclosure := Results m ∧ Observation m id
  otherTimingClaims := ∀ cost : Obs → Nat, Observation m (fun es => (es.map cost).sum)
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.Lookup
