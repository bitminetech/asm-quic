import Expected.QuicOnStreamResetLayout

namespace Quic.OnStreamReset
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.StreamResetLocal.Registered (publicKey)

structure Trace where
  pre : List Obs
  cleanup : List Event
  post : List Obs

def limit (p : Profile) := (Linked.offsets p).length + Lookup.limit p .stream

def Nested {p} (child : Lookup.Model p .stream) (c : Data p) (es : List Obs) :=
  ∃ s t, Lookup.Public c.d (child.data s) ∧ c.d.l = (child.data s).l ∧
    Lookup.Witness child s t es

structure Model (p : Profile) where
  State : Type
  Call : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  enter : Call → State → Prop
  cleanup : Call → State → List Event → State → Prop
  status : State → Option Address
  memory : Call → State → Bytes
  resources : ∀ c, Resources (data c) (memory c (initial c))
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : Lookup.Model p .stream
  resetProfile : Profile
  reset : StreamResetLocal.Registered.Model resetProfile
  trace : Address → Address → Address → List Obs → List Event → Trace
  checked : Call → State → Trace → Prop

variable {p : Profile} (m : Model p)

def Segment (c : m.Call) := First (m.advance c) (fun s => m.stop c s ∨ m.enter c s)

/-- The transfer to reset, if reached, runs the full instruction relation
    through its continuation. There is no callee precondition in this relation. -/
def Returned (c : m.Call) (t : m.State) :=
  ∃ s, Segment m c (m.initial c) s ∧
    ((m.stop c s ∧ s = t) ∨
     (m.enter c s ∧ ∃ es u, m.cleanup c s es u ∧ Segment m c u t ∧ m.stop c t))

def Gives (c : m.Call) (t : m.State) :=
  m.status t = some status ∧ Exact (m.resources c) (m.memory c t)

def recorded (d : Data p) (xs : List Obs) (ys : List Event) :=
  m.trace d.entry d.base d.d.v.answer xs ys

def Seen (c : m.Call) (es : List Event) :=
  ((m.data c).d.v.answer = 0 ∧ es = []) ∨
  ∃ h a t l, m.reset.entry l a ∧ m.reset.run l a es t ∧
    publicKey (m.reset.input a) = key (m.resources c) h

structure Witness (c : m.Call) (t : m.State) (es : Trace) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  trace : ∃ xs ys, Nested m.child (m.data c) xs ∧ Seen m c ys ∧ es = recorded m (m.data c) xs ys
  bound : es.pre.length + es.post.length ≤ limit p ∧
    es.cleanup.length ≤ 128 + 2424 * ((m.resources c).tx.length + (m.resources c).rx.length)
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → False

def Public (a b : Data p) := a.entry = b.entry ∧ Lookup.Public a.d b.d
def Same (c d : m.Call) := Public (m.data c) (m.data d) ∧
  ∀ h h', key (m.resources c) h = key (m.resources d) h'

def Observation {α : Type} (project : Trace → α) := ∀ c d,
  Same m c d → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def Unique := ∀ c s x t y u, m.cleanup c s x t → m.cleanup c s y u → t = u
def Separate := ∀ c s, m.stop c s → ¬ m.enter c s

def requirements : Quic.Baseline.Requirements where
  image := Linked.image p
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m
  priorContentsIndependent := Results m ∧ Every m
  rollback := Rollback m
  commitPropagation := Results m ∧ Every m
  memoryBounds := Every m
  resourceOwnership := Results m ∧ Every m
  lifetime := Every m
  noBorrowedPendingAccess := Every m
  cancellationSafety := Every m
  noDoubleRelease := Results m ∧ Every m
  transferredObligations := Results m ∧ Every m
  calleePreconditions := Linked.Registered p ∧ Equal (Lookup.requirements m.child) ∧
    m.resetProfile = p ∧ Equal (StreamResetLocal.Registered.requirements m.reset) ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Observation m id
  publicControlAndAddresses := Observation m id
  callerConfidentialityObligations := Observation m id
  timingModel := ∀ cost : Trace → Nat, Observation m cost
  permittedDisclosure := Results m ∧ Observation m id
  otherTimingClaims := ∀ cost : Trace → Nat, Observation m cost
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.OnStreamReset
