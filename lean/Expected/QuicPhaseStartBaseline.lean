import Expected.QuicPhaseStartContract
import Proofs.Baseline
import Expected.QuicPhaseStartLinked
import Reference.QuicPhaseStart
import Requirements.QuicPTOPeriodUncapped

namespace Quic.PhaseStart.Registered

open Quic.PTOPeriod.Linked (Profile pageSize fixed callLength)
open Quic.PTOPeriodUncapped (PublicWords smoothOffset varianceOffset delayOffset countOffset)

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → List Site
  | .linuxX86 =>
    [⟨0x474e, [0xe8, 0x49, 0x47, 0x00, 0x00], [0x49, 0x8b, 0x86, 0xc0, 0x00, 0x00, 0x00]⟩,
     ⟨0x12, [0xe8, 0x0d, 0x00, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x08]⟩]
  | .macosX86 =>
    [⟨0x474e, [0xe8, 0x49, 0x47, 0x00, 0x00], [0x49, 0x8b, 0x86, 0xc0, 0x00, 0x00, 0x00]⟩,
     ⟨0x12, [0xe8, 0x0d, 0x00, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x08]⟩]
  | .windowsX86 =>
    [⟨0x474e, [0xe8, 0x49, 0x47, 0x00, 0x00], [0x49, 0x8b, 0x86, 0xc0, 0x00, 0x00, 0x00]⟩,
     ⟨0x12, [0xe8, 0x0d, 0x00, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x08]⟩]
  | .linuxArm =>
    [⟨0x4614, [0x85, 0x11, 0x00, 0x94], [0x89, 0x63, 0x40, 0xf9]⟩,
     ⟨0x24, [0x09, 0x00, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9]⟩]
  | .macosArm =>
    [⟨0x4614, [0x85, 0x11, 0x00, 0x94], [0x89, 0x63, 0x40, 0xf9]⟩,
     ⟨0x24, [0x09, 0x00, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9]⟩]
  | .windowsArm =>
    [⟨0x4614, [0x85, 0x11, 0x00, 0x94], [0x89, 0x63, 0x40, 0xf9]⟩,
     ⟨0x24, [0x09, 0x00, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9]⟩]
  | .linuxRV =>
    [⟨0x3c58, [0xef, 0x30, 0x90, 0x45], [0x83, 0x32, 0x0d, 0x0c]⟩,
     ⟨0x30, [0xef, 0x00, 0x00, 0x03], [0x82, 0x60]⟩]

structure Load (p : Profile) where
  site : Site
  selected : site ∈ incoming p
  slide : Word
  aligned : slide.toNat % pageSize p = 0
  fixedELF : fixed p = true → slide = 0
  entryNoWrap : ((Linked.sites p).timer + slide).toNat = ((Linked.sites p).timer.toNat : Int) + slide.toInt
  ptoNoWrap : ((Linked.sites p).pto + slide).toNat = ((Linked.sites p).pto.toNat : Int) + slide.toInt
  lower : site.distance ≤ ((Linked.sites p).timer + slide).toNat

def Load.base {p} (l : Load p) : Word := (Linked.sites p).timer + l.slide
def Load.callPC {p} (l : Load p) : Word := l.base - BitVec.ofNat 64 l.site.distance
def Load.returnPC {p} (l : Load p) : Word := l.callPC + callLength p
def Load.pto {p} (l : Load p) : Word := (Linked.sites p).pto + l.slide
def Load.continuation {p} (l : Load p) : Word := (Linked.sites p).continuation + l.slide

def LoadedCall {p} (load : Load p) (byte : Word → BitVec 8) : Prop :=
  ∀ i (hi : i < (load.site.call ++ load.site.continuation).length),
    byte (load.callPC + BitVec.ofNat 64 i) = (load.site.call ++ load.site.continuation)[i].toBitVec

def fetchTail : Profile → List UInt8
  | .linuxRV => [1, 0]
  | _ => []

def steps : Profile → Nat
  | .linuxRV => 66
  | _ => 59

abbrev Event := Word × List (Word × Nat) × List (Word × Nat)

def embed (e : Quic.PTOPeriodUncapped.Event) : Event := (e.1, e.2.1.toList, e.2.2.toList)

structure Public where
  base : Word
  conn : Word
  clock : Word
  stack : Word
  returnPC : Word
  now : Word
  values : PublicWords

def timerWrites (a : Public) : List (Word × Nat) :=
  [(a.conn + phaseFirstOffset, 8), (a.conn + previousUntilOffset, 8)]

def timerReads (a : Public) : List (Word × Nat) :=
  [(a.clock, 8), (a.conn + nextOffset, 8), (a.conn + smoothOffset, 8), (a.conn + varianceOffset, 8), (a.conn + delayOffset, 8),
   (a.conn + countOffset, 8)]

def stackWrites (p : Profile) (a : Public) : List (Word × Nat) :=
  let f := a.stack - 48
  match p with
  | .linuxX86 | .macosX86 | .windowsX86 => [(f, 8), (f+8, 8), (f+16, 8), (f+24, 8), (f+32, 8)]
  | .linuxArm | .macosArm | .windowsArm => [(f, 16), (f+16, 16), (f+16, 8), (f+24, 8), (f+32, 8), (f+40, 8)]
  | .linuxRV => [(f, 8), (f+8, 8), (f+16, 8), (f+24, 8), (f+32, 8)]

def stackReads (p : Profile) (a : Public) : List (Word × Nat) :=
  match p with
  | .linuxX86 | .macosX86 | .windowsX86 => (a.stack, 8) :: stackWrites p a
  | _ => stackWrites p a

def BoundedAccess (p : Profile) (a : Public) (event : Event) : Prop :=
  (∀ r ∈ event.2.1, r ∈ timerReads a ++ stackReads p a) ∧
  (∀ w ∈ event.2.2, w ∈ timerWrites a ++ stackWrites p a)

/-- Exclusive write ownership and shared read permission for each permitted byte. -/
structure AccessPolicy (p : Profile) (a : Public) where
  readable : Word → Prop
  writable : Word → Prop
  read : ∀ r ∈ timerReads a ++ stackReads p a, ∀ i < r.2, readable (r.1 + BitVec.ofNat 64 i)
  write : ∀ w ∈ timerWrites a ++ stackWrites p a, ∀ i < w.2, writable (w.1 + BitVec.ofNat 64 i)

def Within (policy : AccessPolicy p a) (e : Event) : Prop :=
  (∀ r ∈ e.2.1, ∀ i < r.2, policy.readable (r.1 + BitVec.ofNat 64 i)) ∧
  (∀ w ∈ e.2.2, ∀ i < w.2, policy.writable (w.1 + BitVec.ofNat 64 i))

structure Target (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  publicView : State → Public
  entry : Load p → State → Prop
  fetched : State → List Event → State → Prop
  schedule : State → List Event → Prop
  memory : State → Memory
  referenceMemory : State → Memory
  status : State → Word
  pc : State → Word
  abi : State → State → Prop
  calls : Load p → State → List Event → State → Prop
  noExternalEffect : State → State → Prop

def Run (m : Target p) (s t : m.State) (trace : List Event) : Prop :=
  m.schedule s trace ∧ m.fetched s trace t ∧ m.memory t = m.referenceMemory s ∧ m.abi s t

/-- Every replay for the proved instruction count must give the same observations
and the full output and ABI guarantees. The second execution assumes only fetch. -/
def Replay (m : Target p) : Prop :=
  ∀ s t a, Run m s t a → ∀ b u, m.fetched s b u → b.length = a.length →
    b = a ∧ Run m s u b

def Executes (m : Target p) (P : Load p → m.State → List Event → m.State → Prop) : Prop :=
  ∀ l s trace t, m.entry l s → Run m s t trace → P l s trace t

def statusCorrect (m : Target p) : Prop :=
  Executes m fun _ _ _ t =>
    m.status t = 0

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
  ∀ l s, m.entry l s → ∃ trace t, Run m s t trace ∧ m.calls l s trace t

def requirements (p : Profile) (m : Target p) : Quic.Baseline.Requirements where
  image := m.image ++ fetchTail p
  referenceStatus := statusCorrect m
  sufficientCapacity := statusOutOfRange m
  referenceOutput := Replay m ∧ ∀ l s, m.entry l s → ∃ trace t, Run m s t trace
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
    w ∈ timerWrites (m.publicView s) ++ stackWrites p (m.publicView s)
  memoryOrdering := effects m
  terminationAndBounds := ∀ l s, m.entry l s → ∃ trace t, Run m s t trace ∧ trace.length ≤ steps p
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

end Quic.PhaseStart.Registered
