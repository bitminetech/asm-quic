import Expected.QuicConnCloseLinked
import Expected.QuicConnCloseContract
import Expected.QuicCloseTimerBaseline

namespace Quic.ConnClose.Registered

open Quic.PTOPeriod.Linked (Profile)
open Linked (Load)
open Quic.CloseTimer.Registered renaming Public → TimerPublic, timerReads → timerReadsAt, timerWrites → timerWritesAt, stackReads → stackReadsAt, stackWrites → stackWritesAt

def steps : Profile → Nat
  | .linuxRV => 83
  | _ => 75

abbrev Event := Word × List (Word × Nat) × List (Word × Nat)

def embed (e : Quic.PTOPeriodUncapped.Event) : Event := (e.1, e.2.1.toList, e.2.2.toList)

structure Public where
  base : Word
  timer : TimerPublic
  error : Word
  reason : Word
  lifecycle : Word
  priorReasonZero : Bool

def candidateReads (p : Profile) (a : Public) : List (Word × Nat) :=
  [(a.timer.conn + stateOffset, 8), (a.timer.conn + flagsOffset, 8), (a.error, 8),
   (a.timer.conn + reasonOffset, 8), (a.reason, 8)] ++
    (timerReadsAt a.timer ++ stackReadsAt p a.timer)

def candidateWrites (p : Profile) (a : Public) : List (Word × Nat) :=
  [(a.timer.conn + stateOffset, 8), (a.timer.conn + flagsOffset, 8), (a.timer.conn + errorOffset, 8),
   (a.timer.conn + reasonOffset, 8)] ++
    (timerWritesAt a.timer ++ stackWritesAt p a.timer)

def BoundedAccess (p : Profile) (a : Public) (event : Event) : Prop :=
  (∀ r ∈ event.2.1, r ∈ candidateReads p a) ∧
  (∀ w ∈ event.2.2, w ∈ candidateWrites p a)

/-- Exclusive write ownership and shared read permission for each permitted byte. -/
structure AccessPolicy (p : Profile) (a : Public) where
  readable : Word → Prop
  writable : Word → Prop
  read : ∀ r ∈ candidateReads p a, ∀ i < r.2, readable (r.1 + BitVec.ofNat 64 i)
  write : ∀ w ∈ candidateWrites p a, ∀ i < w.2, writable (w.1 + BitVec.ofNat 64 i)

def Within (policy : AccessPolicy p a) (e : Event) : Prop :=
  (∀ r ∈ e.2.1, ∀ i < r.2, policy.readable (r.1 + BitVec.ofNat 64 i)) ∧
  (∀ w ∈ e.2.2, ∀ i < w.2, policy.writable (w.1 + BitVec.ofNat 64 i))

structure Target (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  publicView : State → Public
  entry : Load p → State → Prop
  fetched : Load p → State → List Event → State → Prop
  schedule : State → List Event → Prop
  memory : State → Memory
  referenceStatus : State → Word
  referenceMemory : State → Memory
  status : State → Word
  pc : State → Word
  abi : State → State → Prop
  calls : Load p → State → List Event → State → Prop
  noExternalEffect : State → State → Prop

def Run (m : Target p) (l : Load p) (s t : m.State) (trace : List Event) : Prop :=
  m.schedule s trace ∧ m.fetched l s trace t ∧ m.memory t = m.referenceMemory s ∧ m.abi s t

/-- The complete fetched execution is unique, including the optional timer tail. -/
def Replay (m : Target p) : Prop :=
  ∀ l s t a, Run m l s t a → ∀ b u, m.fetched l s b u → b = a ∧ Run m l s u b

def Executes (m : Target p) (P : Load p → m.State → List Event → m.State → Prop) : Prop :=
  ∀ l s trace t, m.entry l s → Run m l s t trace → P l s trace t

def statusCorrect (m : Target p) : Prop :=
  Executes m fun _ s _ t => m.status t = m.referenceStatus s

def rollback (m : Target p) : Prop := Executes m fun _ s _ t => m.status t ≠ 0 → m.memory t = m.memory s

def statusOutOfRange (m : Target p) : Prop := Executes m fun _ _ _ t => m.status t = 0

def sameTrace (m : Target p) : Prop :=
  ∀ s t a b, m.publicView s = m.publicView t → m.schedule s a → m.schedule t b → a = b

def cost (retire : Nat) (charge : Event → Nat) (trace : List Event) : Nat :=
  retire * trace.length + (trace.map charge).sum

def sameCost (m : Target p) : Prop :=
  ∀ s t a b, m.publicView s = m.publicView t → m.schedule s a → m.schedule t b →
    ∀ retire charge, cost retire charge a = cost retire charge b

def effects (m : Target p) : Prop := Executes m fun _ s _ t => m.noExternalEffect s t

def callBound (m : Target p) : Prop :=
  ∀ l s, m.entry l s → ∃ trace t, Run m l s t trace ∧ m.calls l s trace t

def requirements (p : Profile) (m : Target p) : Quic.Baseline.Requirements where
  image := m.image
  referenceStatus := statusCorrect m
  sufficientCapacity := statusOutOfRange m
  referenceOutput := Replay m ∧ ∀ l s, m.entry l s → ∃ trace t, Run m l s t trace
  priorContentsIndependent := sameTrace m
  rollback := rollback m
  commitPropagation := statusCorrect m ∧ effects m
  memoryBounds := ∀ s trace, m.schedule s trace → ∀ e ∈ trace,
    BoundedAccess p (m.publicView s) e ∧ ∀ policy : AccessPolicy p (m.publicView s), Within policy e
  resourceOwnership := effects m
  lifetime := effects m
  noBorrowedPendingAccess := effects m
  cancellationSafety := statusCorrect m ∧ effects m
  noDoubleRelease := effects m
  transferredObligations := effects m
  calleePreconditions := callBound m
  callingConvention := Executes m (fun l s _ t => m.abi s t ∧ m.pc t = l.returnPC)
  concurrency := ∀ s trace, m.schedule s trace → ∀ e ∈ trace, ∀ w ∈ e.2.2,
    w ∈ candidateWrites p (m.publicView s)
  memoryOrdering := effects m
  terminationAndBounds := ∀ l s, m.entry l s → ∃ trace t, Run m l s t trace ∧ trace.length ≤ steps p
  progressAssumptions := effects m
  confidentialityClassification := sameTrace m
  publicControlAndAddresses := sameTrace m
  callerConfidentialityObligations := sameTrace m
  timingModel := sameCost m
  permittedDisclosure := statusCorrect m ∧ sameTrace m
  otherTimingClaims := sameCost m
  interactionReference := effects m
  effectPaths := rollback m ∧ effects m
  queuedOwnership := effects m
  integrationClaims := callBound m

end Quic.ConnClose.Registered
