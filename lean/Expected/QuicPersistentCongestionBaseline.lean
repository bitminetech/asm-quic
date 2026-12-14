import Expected.QuicPersistentCongestionTrace

namespace Quic.PersistentCongestion.Baseline

open Quic.CCLost (AlignedExtent Apart TraceEvent connectionSize relativeAddress)
open Quic.Put24.Contract (Profile Load)
open Quic.Baseline (Region)

def codeSize : ISA → Nat
  | .x86 | .arm => 108
  | .rv => 132

def stackSize : ISA → Nat
  | .x86 => 8
  | _ => 0

/-- Exact x86 instruction lengths. RV permits the four-byte fetch envelope
even for compressed instructions. -/
def fetchWidth (isa : ISA) (site : Nat) : Nat :=
  match isa, site with
  | .x86, 0 | .x86, 33 | .x86, 42 | .x86, 69 | .x86, 98 => 7
  | .x86, 7 | .x86, 51 | .x86, 54 | .x86, 59 | .x86, 64 => 3
  | .x86, 10 | .x86, 16 => 4
  | .x86, 20 => 6
  | .x86, 28 => 5
  | .x86, 76 | .x86, 87 => 11
  | .x86, 107 => 1
  | .x86, _ => 2
  | _, _ => 4

def byteOf (p : Word) (n : Nat) (addr : Word) : Prop :=
  ∃ i, i < n ∧ addr = relativeAddress p i

def contained (p : Word) (n : Nat) (access : Word × Nat) : Prop :=
  ∀ i, i < access.2 → byteOf p n (relativeAddress access.1 i)

def validExtents (isa : ISA) (a : Addresses) : Prop :=
  (Region.mk a.base (codeSize isa)).Valid ∧ AlignedExtent a.conn connectionSize ∧
  AlignedExtent a.span 8 ∧ (isa = .x86 → AlignedExtent a.stack 8)

def Partition (isa : ISA) (a : Addresses) : Prop :=
  Apart a.conn connectionSize a.base (codeSize isa) ∧ Apart a.conn connectionSize a.span 8 ∧
  (isa = .x86 → Apart a.conn connectionSize a.stack 8)

def AllowedRead (isa : ISA) (a : Addresses) (r : Word × Nat) : Prop :=
  contained a.conn connectionSize r ∨ contained a.span 8 r ∨
    (isa = .x86 ∧ contained a.stack 8 r)

def DeclaredWrite (a : Addresses) (r : Word × Nat) : Prop :=
  r = (a.conn + 0x8b8,8) ∨ r = (a.conn + 0x8c8,8) ∨ r = (a.conn + 0x8d8,8)

def Scoped (isa : ISA) (a : Addresses) (observed : List TraceEvent) : Prop :=
  ∀ ev ∈ observed, (∃ off, ev.1 = relativeAddress a.base off ∧
      contained a.base (codeSize isa) (ev.1,fetchWidth isa off)) ∧
    (∀ read, ev.2.1 = some read → AllowedRead isa a read) ∧
    (∀ write, ev.2.2 = some write → DeclaredWrite a write ∧ contained a.conn connectionSize write)

def untouched (conn : Word) (byte : Word) : Prop :=
  ¬ byteOf (conn + 0x8b8) 8 byte ∧ ¬ byteOf (conn + 0x8c8) 8 byte ∧
  ¬ byteOf (conn + 0x8d8) 8 byte

/-- All scratch activity is local to the modeled invocation. The data
addresses and the public branch conditions are the architectural disclosure. -/
def PublicAgreement (a₁ a₂ : Addresses) (s₁ s₂ : RecoveryState) (span₁ span₂ : Word) : Prop :=
  a₁.base = a₂.base ∧ a₁.conn = a₂.conn ∧ a₁.span = a₂.span ∧ a₁.stack = a₂.stack ∧
  let c₁ := controls s₁ span₁
  let c₂ := controls s₂ span₂
  c₁.fitVariance = c₂.fitVariance ∧ (c₁.fitVariance = true →
    c₁.aboveVarianceFloor = c₂.aboveVarianceFloor ∧ c₁.firstAddFits = c₂.firstAddFits ∧
      (c₁.firstAddFits = true → c₁.secondAddFits = c₂.secondAddFits ∧
        (c₁.secondAddFits = true → c₁.doubleFits = c₂.doubleFits ∧
          (c₁.doubleFits = true → c₁.tripleFits = c₂.tripleFits ∧
            (c₁.tripleFits = true → c₁.aboveDuration = c₂.aboveDuration)))))

def TraceExpected : Prop :=
  ∀ isa a₁ a₂ s₁ s₂ span₁ span₂, PublicAgreement a₁ a₂ s₁ s₂ span₁ span₂ →
    trace isa a₁ (controls s₁ span₁) = trace isa a₂ (controls s₂ span₂)

def TimingExpected : Prop :=
  ∀ isa a₁ a₂ s₁ s₂ span₁ span₂,
    PublicAgreement a₁ a₂ s₁ s₂ span₁ span₂ →
    ∀ retireCost eventCost, duration retireCost eventCost (trace isa a₁ (controls s₁ span₁)) =
      duration retireCost eventCost (trace isa a₂ (controls s₂ span₂))

def FootprintExpected : Prop := ∀ isa a c, Scoped isa a (trace isa a c)

def SeparationExpected : Prop :=
  ∀ isa a c, Partition isa a →
    ∀ ev ∈ trace isa a c, ∀ write, ev.2.2 = some write →
      ∀ i, i < write.2 →
        let addr := relativeAddress write.1 i
        ¬ byteOf a.base (codeSize isa) addr ∧ ¬ byteOf a.span 8 addr ∧
          (isa = .x86 → ¬ byteOf a.stack 8 addr)

/-- The scheduler grants the connection write lease for the duration of the
call. Competing reads or writes have disjoint caller-supplied extents.
For RV the lease must also cover backing physical addresses. -/
def ConcurrentExpected : Prop :=
  ∀ isa a c peer size, Apart a.conn connectionSize peer size →
    ∀ ev ∈ trace isa a c, ∀ write, ev.2.2 = some write →
      ∀ i, i < write.2 → ¬ byteOf peer size (relativeAddress write.1 i)

/-- The write data are determined by the comparison and latest RTT alone.
There is no dependence on the prior value of any destination byte. -/
def plannedWrites (a : Addresses) (s : RecoveryState) (span : Word) :
    List (Word × Word) :=
  if s.duration < span.toNat then
    [(a.conn+0x8b8,2400),(a.conn+0x8c8,0),(a.conn+0x8d8,s.latestRTT)]
  else []

def IndependenceExpected : Prop :=
  ∀ a s₁ s₂ span₁ span₂,
    (s₁.duration < span₁.toNat ↔ s₂.duration < span₂.toNat) →
    s₁.latestRTT = s₂.latestRTT →
    plannedWrites a s₁ span₁ = plannedWrites a s₂ span₂

def ExpectedWrites : Prop :=
  ∀ isa a s span,
    ((trace isa a (controls s span)).filterMap fun event => event.2.2).map Prod.fst =
      (plannedWrites a s span).map Prod.fst

/-- Every model uses its own machine state, complete byte frame and return
representation. The generic layer registers the complete requirement record
for those target-specific statements and the shared leaf obligations. -/
structure CoreClaims where
  image : List UInt8
  result : Prop
  capacity : Prop
  rollback : Prop
  frame : Prop
  execution : Prop
  deterministic : Prop
  effects : Prop
  integration : Prop

def requirements (r : CoreClaims) : Quic.Baseline.Requirements where
  image := r.image
  referenceStatus := r.result
  sufficientCapacity := r.capacity ∧ r.execution
  referenceOutput := r.result ∧ r.frame
  priorContentsIndependent := IndependenceExpected
  rollback := r.rollback
  commitPropagation := r.result ∧ ExpectedWrites
  memoryBounds := FootprintExpected
  resourceOwnership := r.capacity ∧ SeparationExpected
  lifetime := r.execution ∧ r.effects
  noBorrowedPendingAccess := r.effects
  cancellationSafety := r.effects
  noDoubleRelease := r.effects
  transferredObligations := r.effects
  calleePreconditions := r.capacity ∧ r.integration
  callingConvention := r.result ∧ r.integration
  concurrency := ConcurrentExpected
  memoryOrdering := r.effects ∧ ConcurrentExpected
  terminationAndBounds := r.execution ∧ r.deterministic
  progressAssumptions := r.capacity ∧ r.execution
  confidentialityClassification := TraceExpected
  publicControlAndAddresses := TraceExpected
  callerConfidentialityObligations := TraceExpected
  timingModel := TimingExpected
  permittedDisclosure := TraceExpected
  otherTimingClaims := TimingExpected
  interactionReference := r.effects
  effectPaths := r.effects ∧ ExpectedWrites
  queuedOwnership := r.effects
  integrationClaims := r.integration

end Quic.PersistentCongestion.Baseline
