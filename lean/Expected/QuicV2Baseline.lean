import Expected.QuicV2Linked
import Expected.QuicSetLossTimerRFCPath
import Requirements.QuicV2

namespace Quic.V2.Registered
open Quic.Vget (Word TraceEvent relativeAddress)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (First)
open Quic.Baseline (Region)

/-- Only reached width selectors belong to the public trace. -/
structure Public where
  base : Word
  leaf : Word
  resume : Word
  stack : Word
  wire : Word
  count : Word
  out : Word
  extent : Word
  first : Nat
  second : Nat
  deriving DecidableEq

def publicKey {p : Profile} (l : Load p) (sp wire count out n : Word) (read : Word → BitVec 8) : Public :=
  let a := Quic.Vget.width n read wire
  let b := if a < n.toNat then 2 ^ ((read (relativeAddress wire a)).toNat / 64) else 0
  ⟨l.actualEntry,Linked.leaf l,Linked.resume l,sp,wire,count,out,n,a,b⟩

def frameSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 144
  | .linuxRV => 160
  | _ => 144

def frame (p : Profile) (k : Public) : Region :=
  ⟨k.stack - BitVec.ofNat 64 (frameSize p),frameSize p + p.stack⟩

def inputRegions (k : Public) : List Region := [⟨k.count,8⟩,⟨k.wire,k.extent.toNat⟩]

structure Lease where
  ordinary : Word → Prop
  readable : Word → Prop
  exclusive : Word → Prop
  executable : Word → Prop
  concurrent : List (Region × Bool)

structure Owned (p : Profile) (k : Public) (lease : Lease) : Prop where
  extent : k.wire.toNat + k.extent.toNat < 2^64
  room : frameSize p ≤ k.stack.toNat
  stack : (frame p k).Valid
  output : (Region.mk k.out 24).Valid
  separate : (frame p k).Disjoint ⟨k.out,24⟩
  aligned : k.out.toNat % 8 = 0
  inputs : ∀ r ∈ inputRegions k, r.Valid ∧ r.base.toNat % 8 = 0 ∧
    r.Disjoint (frame p k) ∧ r.Disjoint ⟨k.out,24⟩ ∧
    ∀ a, r.Contains a → lease.readable a ∧ lease.ordinary a
  writes : ∀ r ∈ [frame p k,Region.mk k.out 24], ∀ a, r.Contains a →
    lease.ordinary a ∧ lease.exclusive a
  interference : ∀ pair ∈ lease.concurrent, pair.1.Disjoint (frame p k) ∧
    pair.1.Disjoint ⟨k.out,24⟩ ∧ (pair.2 = true → ∀ r ∈ inputRegions k, pair.1.Disjoint r)

/-- Both nested leaf traces are charged, as are the saving, staging and restore instructions. -/
def limit : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 272
  | .linuxRV => 288
  | _ => 240

structure Model (p : Profile) where
  image : List UInt8
  callee : Prop
  Call : Type
  State : Type
  input : Call → List UInt8
  key : Call → Public
  lease : Call → Lease
  initial : Call → State
  step : Call → State → Option State
  stop : Call → State → Prop
  abi : Call → State → Prop
  status : State → Option Word
  unchanged : Call → State → Prop
  published : Call → State → Output → Prop
  execution : Call → State → List TraceEvent → Prop
  plan : Public → List TraceEvent

variable {p : Profile} (m : Model p)

def Returned (a : m.Call) (t : m.State) := First (m.step a) (m.stop a) (m.initial a) t

def Matches (a : m.Call) (t : m.State) :=
  match result (m.input a) with
  | .ok fields => m.status t = some 0 ∧ m.published a t fields
  | .error code => code = 2 ∧ m.status t = some 2 ∧ m.unchanged a t

structure Witness (a : m.Call) (t : m.State) (es : List TraceEvent) : Prop where
  first : Returned m a t
  execution : m.execution a t es
  observed : es = m.plan (m.key a)
  bound : es.length ≤ limit p
  owned : Owned p (m.key a) (m.lease a)
  abi : m.abi a t
  result : Matches m a t

def Total := ∀ a, ∃ t es, Witness m a t es
def Every := ∀ a t, Returned m a t → ∃ es, Witness m a t es
def Control := ∀ a b, m.key a = m.key b → ∀ t u x y, Witness m a t x → Witness m b u y → x = y
def Costs := ∀ a b, m.key a = m.key b → ∀ t u x y, Witness m a t x → Witness m b u y →
  ∀ rc ec, Quic.Vget.Registered.duration rc ec x = Quic.Vget.Registered.duration rc ec y
def Sufficient := ∀ a t, Returned m a t → 16 ≤ (m.input a).length → m.status t = some 0
def Reference := ∀ a t, Returned m a t → Matches m a t
def Independent := ∀ a b, m.input a = m.input b → ∀ t u, Returned m a t → Returned m b u →
  m.status t = m.status u ∧ Matches m a t ∧ Matches m b u
def Rollback := ∀ a t, Returned m a t → m.status t ≠ some 0 → m.unchanged a t

def requirements : Quic.Baseline.Requirements where
  image := m.image
  referenceStatus := Reference m
  sufficientCapacity := Sufficient m
  referenceOutput := Reference m
  priorContentsIndependent := Independent m
  rollback := Rollback m
  commitPropagation := Rollback m ∧ Every m
  memoryBounds := Every m
  resourceOwnership := Every m
  lifetime := Every m
  noBorrowedPendingAccess := Every m
  cancellationSafety := Every m
  noDoubleRelease := Every m
  transferredObligations := Every m
  calleePreconditions := m.callee ∧ Linked.Bound p ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Control m
  publicControlAndAddresses := Control m
  callerConfidentialityObligations := Control m
  timingModel := Costs m
  permittedDisclosure := Independent m ∧ Control m
  otherTimingClaims := Costs m
  interactionReference := Every m
  effectPaths := Rollback m ∧ Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.V2.Registered
