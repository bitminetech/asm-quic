import Proofs.Baseline
import Expected.QuicSetLossTimerRFCPath
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.Registered
open Quic.PTOPeriod.Linked (Profile pageSize fixed)
open Quic.SetLossTimer.Linked (Site)
open Quic.Baseline (Region)

def fetchImage (p : Profile) : List UInt8 :=
  Artifact.image p ++ if p = .linuxRV then [0x13,0] else []

def setup (p : Profile) (site : Site) : List UInt8 :=
  match p with
  | .linuxX86 | .macosX86 | .windowsX86 =>
    if site.symbol = "quic_record_sent" then [0x4c,0x89,0xe7,0x48,0x8d,0xb3,0xd0,0x00,0x00,0x00]
    else [0x48,0x89,0xdf,0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00]
  | .linuxArm | .macosArm | .windowsArm =>
    if site.symbol = "quic_record_sent" then [0xe0,0x03,0x15,0xaa,0x61,0x42,0x03,0x91]
    else if site.symbol = "quic_on_loss_timer" then [0xe0,0x03,0x13,0xaa,0x01,0x43,0x03,0x91]
    else [0xe0,0x03,if site.symbol = "quic_on_datagram" then 0x18 else 0x13,0xaa,0x61,0x43,0x03,0x91]
  | .linuxRV =>
    if site.symbol = "quic_record_sent" then [0x4e,0x85,0x93,0x85,0x04,0x0d]
    else if site.symbol = "quic_on_loss_timer" then [0x26,0x85,0x93,0x05,0x0b,0x0d]
    else [if site.symbol = "quic_on_datagram" then 0x5a else 0x26,0x85,0x93,0x85,0x0c,0x0d]

structure Load (p : Profile) where
  site : Site
  selected : site ∈ Artifact.incoming p
  slide : Word
  aligned : slide.toNat % pageSize p = 0
  fixedELF : fixed p = true → slide = 0
  relocated : ((Artifact.entry p + slide).toNat : Int) = (Artifact.entry p).toNat + slide.toInt
  edges : ∀ e ∈ Artifact.incoming p ++ Artifact.nested p,
    ((Artifact.callPC p slide e).toNat : Int) = (Artifact.entry p + slide).toNat + e.offset
  callees : ∀ target, ((Artifact.entry p + slide + Artifact.calleeOffset p target).toNat : Int) =
    (Artifact.entry p + slide).toNat + (Artifact.calleeOffset p target).toInt

def Load.base {p} (l : Load p) := Artifact.entry p + l.slide
def Load.ret {p} (l : Load p) := Artifact.returnPC p l.slide l.site
def Load.space {p} (l : Load p) := l.base + Artifact.calleeOffset p .space
def Load.period {p} (l : Load p) := l.base + Artifact.calleeOffset p .pto

def Loaded (byte : Word → BitVec 8) (executable : Word → Prop) (a : Word) (bs : List UInt8) : Prop :=
  (Region.mk a bs.length).Valid ∧
  ∀ i (h : i < bs.length), byte (a + BitVec.ofNat 64 i) = bs[i].toBitVec ∧ executable (a + BitVec.ofNat 64 i)

structure Binding {p} (l : Load p) (byte : Word → BitVec 8) (executable : Word → Prop) : Prop where
  timer : Loaded byte executable l.base (fetchImage p)
  caller : Loaded byte executable (Artifact.callPC p l.slide l.site - BitVec.ofNat 64 (setup p l.site).length)
    (setup p l.site ++ l.site.call ++ l.site.continuation)
  nested : ∀ e ∈ Artifact.nested p,
    Loaded byte executable (Artifact.callPC p l.slide e) (e.call ++ e.continuation)

def stackDepth : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 80
  | _ => 64

def returnSlot : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 0

def steps : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 370
  | .linuxArm | .windowsArm | .macosArm => 365
  | .linuxRV => 390

def codeRegions {p} (l : Load p) : List Region :=
  [⟨l.base,(fetchImage p).length⟩, ⟨l.space,64⟩, ⟨l.period,192⟩,
   ⟨Artifact.callPC p l.slide l.site - BitVec.ofNat 64 (setup p l.site).length,
    (setup p l.site ++ l.site.call ++ l.site.continuation).length⟩]

def stackRegion (p : Profile) (sp : Word) : Region :=
  ⟨sp - BitVec.ofNat 64 (stackDepth p), stackDepth p + returnSlot p⟩

structure Geometry {p} (l : Load p) (sp conn clock : Word) : Prop where
  alignment : sp.toNat % 16 = returnSlot p ∧ conn.toNat % 8 = 0 ∧ clock.toNat % 8 = 0
  room : stackDepth p ≤ sp.toNat
  stack : (stackRegion p sp).Valid
  buffers : ∀ r ∈ [Region.mk conn Quic.PTOPeriod.connectionSize, Region.mk clock 8],
    (stackRegion p sp).Disjoint r
  code : ∀ r ∈ codeRegions l, r.Valid ∧ (stackRegion p sp).Disjoint r ∧
    (Region.mk conn Quic.PTOPeriod.connectionSize).Disjoint r
  separateReturn : Outside l.base l.space l.period l.ret

structure Target (p : Profile) where
  Call : Type
  State : Type
  Event : Type
  load : Call → Load p
  start : Call → State
  admitted : Call → Prop
  inputs : Call → Inputs
  samePublic : Call → Call → Prop
  advance : Word → State → Option State
  pc : State → Option Word
  status : State → Option Word
  output : Call → State → Word → Prop
  abi : Call → State → Prop
  fetched : Call → List Event → State → Prop
  scheduled : Call → List Event → Prop
  permitted : Call → List Event → Prop

variable {p : Profile} (m : Target p)

def Returns (c : m.Call) (t : m.State) : Prop :=
  First (m.advance (m.load c).base) (fun u => m.pc u = some (m.load c).ret) (m.start c) t

/-- The only portable effect is the final timer store. Output includes the
byte frame outside the private stack, with the value read at the commit site. -/
structure Witness (c : m.Call) (t : m.State) (trace : List m.Event) : Prop where
  returns : Returns m c t
  retired : m.fetched c trace t
  plan : m.scheduled c trace
  access : m.permitted c trace
  limit : trace.length ≤ steps p
  abi : m.abi c t
  status : m.status t = some (reference (m.inputs c)).1
  output : m.output c t (reference (m.inputs c)).2

def Total : Prop := ∀ c, m.admitted c → ∃ t trace, Witness m c t trace
def EveryReturn : Prop := ∀ c, m.admitted c → ∀ t, Returns m c t → ∃ trace, Witness m c t trace
def Success : Prop := ∀ c, m.admitted c → ∀ t, Returns m c t → m.status t = some 0

def durationCost (base : Nat) (charge : m.Event → Nat) (events : List m.Event) :=
  base * events.length + (events.map charge).sum

def PublicSchedule : Prop :=
  ∀ a b, m.admitted a → m.admitted b → m.samePublic a b →
    ∀ x y, m.scheduled a x → m.scheduled b y → x = y

def Independent : Prop :=
  ∀ a b, m.admitted a → m.admitted b → m.samePublic a b →
    ∀ s t, Returns m a s → Returns m b t →
      m.status s = m.status t ∧ ∃ v, m.output a s v ∧ m.output b t v

def Cost : Prop :=
  ∀ a b, m.admitted a → m.admitted b → m.samePublic a b →
    ∀ x y, m.scheduled a x → m.scheduled b y →
      ∀ base charge, durationCost m base charge x = durationCost m base charge y

/-- Each fetched execution is a synchronous sequence of native instructions,
including the actual callees. No resource or OS transitions exist in this core
model. The byte permissions include exclusive access to each store. -/
def LocalOnly : Prop :=
  ∀ c, m.admitted c → ∀ t, Returns m c t →
    ∃ tr, m.fetched c tr t ∧ m.permitted c tr ∧ m.abi c t ∧ m.output c t (reference (m.inputs c)).2

def requirements : Quic.Baseline.Requirements where
  image := fetchImage p
  referenceStatus := EveryReturn m
  sufficientCapacity := Success m
  referenceOutput := Total m ∧ EveryReturn m
  priorContentsIndependent := Independent m
  rollback := Success m
  commitPropagation := Success m ∧ LocalOnly m
  memoryBounds := LocalOnly m
  resourceOwnership := LocalOnly m
  lifetime := LocalOnly m
  noBorrowedPendingAccess := LocalOnly m
  cancellationSafety := LocalOnly m
  noDoubleRelease := LocalOnly m
  transferredObligations := LocalOnly m
  calleePreconditions := Artifact.PlacementsExpected ∧ Total m
  callingConvention := EveryReturn m
  concurrency := LocalOnly m
  memoryOrdering := LocalOnly m
  terminationAndBounds := Total m
  progressAssumptions := Total m
  confidentialityClassification := PublicSchedule m
  publicControlAndAddresses := PublicSchedule m
  callerConfidentialityObligations := PublicSchedule m
  timingModel := Cost m
  permittedDisclosure := Independent m ∧ PublicSchedule m
  otherTimingClaims := Cost m
  interactionReference := LocalOnly m
  effectPaths := LocalOnly m ∧ Success m
  queuedOwnership := LocalOnly m
  integrationClaims := LocalOnly m

end Quic.SetLossTimer.RFC9002.Registered
