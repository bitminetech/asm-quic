import Expected.QuicOnCloseResult

namespace Quic.OnClose
open Quic.Baseline (Address Equal)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)
open Quic.ConnClose.Registered (Event embed Run steps)

def limit (p : Profile) := 32 + Lookup.limit p .connection + steps (Linked.profile p)

structure Model (p : Profile) where
  State : Type
  Call : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  atClose : Call → State → Prop
  status : State → Option Address
  read : Call → State → ByteView
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : Lookup.Model p .connection
  close : ConnClose.Registered.Target (Linked.profile p)
  enter : Call → State → close.State
  leave : close.State → State
  route : Call → State → List Obs → State → Prop

variable {p : Profile} (m : Model p)

def Boundary (c : m.Call) (s t : m.State) :=
  First (m.advance c) (fun u => m.stop c u ∨ m.atClose c u) s t

/-- The two stopping PCs are the external continuation and the exact linked
    close destination. No path predicate refers to the desired output. -/
def Returned (c : m.Call) (t : m.State) :=
  ∃ s, Boundary m c (m.initial c) s ∧ ((m.stop c s ∧ t = s) ∨
    (m.atClose c s ∧ ∃ z ys, m.close.fetched (m.data c).close (m.enter c s) ys z ∧
      Boundary m c (m.leave z) t ∧ m.stop c t))

def Gives (c : m.Call) (t : m.State) :=
  m.status t = some status ∧ Result (m.data c) (m.read c (m.initial c)) (m.read c t)

inductive History (c : m.Call) (t : m.State) : List Event → Prop where
  | direct {pre xs tail : List Obs}
      (skip : ¬ (m.data c).active) (lookup : Nested m.child (m.data c) xs)
      (path : m.route c (m.initial c) ((pre ++ xs) ++ tail) t) :
      History c t (((pre ++ xs) ++ tail).map embed)
  | called {pre xs front tail : List Obs} {s z ys}
      (yes : (m.data c).active) (lookup : Nested m.child (m.data c) xs)
      (path : m.route c (m.initial c) ((pre ++ xs) ++ front) s)
      (arrive : m.atClose c s)
      (entry : m.close.entry (m.data c).close (m.enter c s))
      (view : m.close.publicView (m.enter c s) = (m.data c).publicClose)
      (ran : Run m.close (m.data c).close (m.enter c s) z ys)
      (last : m.route c (m.leave z) tail t) :
      History c t ((((pre ++ xs) ++ front).map embed ++ ys) ++ tail.map embed)

structure Witness (c : m.Call) (t : m.State) (es : List Event) : Prop where
  first : Returned m c t
  checked : History m c t es
  bound : es.length ≤ limit p
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → False

def Public (a b : Data p) := a.entry = b.entry ∧ Lookup.Public a.d b.d ∧
  (a.active ↔ b.active) ∧ (a.active → a.publicClose = b.publicClose)

def Independent := ∀ c d, changes (m.data c) = changes (m.data d) →
  ∀ t u, Returned m c t → Returned m d u → m.status t = m.status u ∧
    ∀ a v, (a,v) ∈ changes (m.data c) → ∀ i, i < 8 →
      m.read c t (Lookup.atByte a i) = m.read d u (Lookup.atByte a i)

def Observation {α : Type} (project : List Event → α) := ∀ c d,
  Public (m.data c) (m.data d) → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := Linked.image p
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m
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
  calleePreconditions := Linked.Registered p ∧ Equal (Lookup.requirements m.child) ∧
    Equal (ConnClose.Registered.requirements (Linked.profile p) m.close) ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Observation m id
  publicControlAndAddresses := Observation m id
  callerConfidentialityObligations := Observation m id
  timingModel := ∀ cost : Event → Nat, Observation m (fun es => (es.map cost).sum)
  permittedDisclosure := Results m ∧ Observation m id
  otherTimingClaims := ∀ cost : Event → Nat, Observation m (fun es => (es.map cost).sum)
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.OnClose
