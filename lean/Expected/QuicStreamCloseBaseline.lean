import Expected.QuicStreamCloseLayout

namespace Quic.StreamClose
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)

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
  status : State → Option Address
  read : Call → State → Address → Option (BitVec 8)
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : Lookup.Model p .stream
  trace : Address → Address → Address → Address → List Obs → List Obs
  checked : Call → State → List Obs → Prop

variable {p : Profile} (m : Model p)

def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t

def Gives (c : m.Call) (t : m.State) :=
  m.status t = some status ∧ Exact (m.data c) (m.read c t)

def recorded (d : Data p) (xs : List Obs) :=
  m.trace d.entry d.base d.d.b.state d.d.v.answer xs

structure Witness (c : m.Call) (t : m.State) (es : List Obs) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  trace : ∃ xs, Nested m.child (m.data c) xs ∧ es = recorded m (m.data c) xs
  bound : es.length ≤ limit p
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → False

def Public (a b : Data p) := a.entry = b.entry ∧ Lookup.Public a.d b.d
def Independent := ∀ c d, Public (m.data c) (m.data d) →
  (m.data c).flags = (m.data d).flags → ∀ t u, Returned m c t → Returned m d u →
  m.status t = m.status u ∧ ∀ off v, Reference (m.data c) = some (off,v) →
    ∀ i, i < 8 → m.read c t (Lookup.atByte ((m.data c).d.b.state+off) i) =
      m.read d u (Lookup.atByte ((m.data d).d.b.state+off) i)
def SafeField : Prop := ∀ c : m.Call,
  let d := m.data c
  d.d.v.answer ≠ 0 → d.changed.Valid ∧ d.flagAddr.toNat % 8 = 0 ∧
  (∀ a, d.changed.Contains a → d.d.b.ram.Contains a) ∧
  (mark (d.flags d.d.v.answer) &&& 16 = 16) ∧
  (mark (d.flags d.d.v.answer) &&& ~~~16 = d.flags d.d.v.answer &&& ~~~16)

def Observation {α : Type} (project : List Obs → α) := ∀ c d,
  Public (m.data c) (m.data d) → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := Linked.image p
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m ∧ SafeField m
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
  calleePreconditions := Linked.Registered p ∧ Equal (Lookup.requirements m.child) ∧ Every m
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

end Quic.StreamClose
