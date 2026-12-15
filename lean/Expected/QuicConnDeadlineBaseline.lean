import Expected.QuicConnDeadlineLayout

namespace Quic.ConnDeadline
open Quic.Baseline (Address Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)
open Quic.WakeAt.Registered (Machine)
variable {p : Profile}

def Args.key (a : Args) (p : Profile) (j : Fin 8) (time prior : Address) :
    WakeAt.Registered.Public :=
  ⟨a.target,a.candidate p j,a.wake,a.base,a.resume p j,time,prior⟩

def Args.events (a : Args) (p : Profile) (j : Fin 8) (time prior : Address) :=
  WakeAt.Registered.trace p (a.key p j time prior)

structure Invocation (m : Machine p) (d : Data p) (j : Fin 8) (time prior : Address)
    (s t : m.State) : Prop where
  admitted : m.admitted (d.ch j) s
  key : m.publicKey (d.ch j) s = d.key p j time prior
  run : m.fetched (d.ch j) s (d.events p j time prior) t
  out : m.Output s t
  abi : m.returned (d.ch j) s t
  zero : m.status t = some 0

structure Model (p : Profile) where
  State : Type
  Call : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  status : State → Option Address
  read : Call → State → Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : Machine p
  trace : Args → List Word → List Obs
  checked : Call → State → List Obs → Prop

variable (m : Model p)

def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t

def Gives (c : m.Call) (t : m.State) :=
  m.status t = some 0 ∧ m.read c t = (m.data c).result

structure Witness (c : m.Call) (t : m.State) (es : List Obs) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  trace : es = m.trace (m.data c).toArgs (m.data c).t.eligible
  bound : es.length ≤ 128
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → False

def Public (a b : Data p) := a.toArgs = b.toArgs ∧ a.t.eligible = b.t.eligible
def Independent := ∀ c d, (m.data c).prior = (m.data d).prior →
  (m.data c).t.eligible = (m.data d).t.eligible → ∀ t u, Returned m c t → Returned m d u →
  m.status t = m.status u ∧ m.read c t = m.read d u

def Observation {α : Type} (project : List Obs → α) := ∀ c d,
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
  calleePreconditions := Linked.Registered p ∧ Equal (m.child.Requirements) ∧ Every m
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

end Quic.ConnDeadline
