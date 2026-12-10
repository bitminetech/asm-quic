import Proofs.Baseline
import Models.QuicVlenARM64
import Reference.QuicVlen

namespace Quic.Vlen.ARM64
open Arm64

structure Entry (base : BitVec 64) (s : State) : Prop where
  running : s.status = .Running
  entryPC : s.pc = base
  image : HasImage base s.mem
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  imageExtent : base.toNat + 76 ≤ 2 ^ 64
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  valueBound : (s.mem.read64 (s.readReg64 .x0)).toNat < 2 ^ 62
  inputOutputDisjoint : ∀ i j, i < 8 → j < 8 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + BitVec.ofNat 64 j
  outputCodeDisjoint : ∀ i j, i < 8 → j < 76 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackAligned : s.sp.toNat % 16 = 0

def fuel (s : State) : Nat :=
  let v := (s.mem.read64 (s.readReg64 .x0)).toNat
  if v < 64 then 8 else if v < 16384 then 11 else
    if v < 1073741824 then 13 else 14

def final (base : BitVec 64) (s : State) := run (program base) (fuel s) s

def TerminationGuarantee : Prop := ∀ base s, Entry base s → (final base s).isSome

def ReferenceGuarantee : Prop := ∀ base s (entry : Entry base s) t trace,
  final base s = some (t, trace) →
  let v := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
  t.mem = s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (width v entry.valueBound))

def FrameGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) → ∀ a,
  (∀ i < 8, a ≠ s.readReg64 .x1 + BitVec.ofNat 64 i) →
  t.mem.read8 a = s.mem.read8 a

def CallGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) →
  t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧
  t.status = .Running ∧ t.trace = s.trace ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → t.regs.read i = s.regs.read i)

def PublicEquivalent (b₁ b₂ : BitVec 64) (s₁ s₂ : State) : Prop :=
  b₁ = b₂ ∧ s₁.readReg64 .x0 = s₂.readReg64 .x0 ∧
  s₁.readReg64 .x1 = s₂.readReg64 .x1 ∧ s₁.readReg64 .lr = s₂.readReg64 .lr ∧
  fuel s₁ = fuel s₂

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ →
  (final b₁ s₁).map Prod.snd = (final b₂ s₂).map Prod.snd

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes
  referenceStatus := CallGuarantee
  sufficientCapacity := TerminationGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
  rollback := CallGuarantee
  commitPropagation := ReferenceGuarantee
  memoryBounds := FrameGuarantee
  resourceOwnership := FrameGuarantee
  lifetime := FrameGuarantee
  noBorrowedPendingAccess := FrameGuarantee
  cancellationSafety := FrameGuarantee
  noDoubleRelease := FrameGuarantee
  transferredObligations := FrameGuarantee
  calleePreconditions := CallGuarantee
  callingConvention := CallGuarantee
  concurrency := FrameGuarantee
  memoryOrdering := CallGuarantee
  terminationAndBounds := TerminationGuarantee
  progressAssumptions := TerminationGuarantee
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := PublicTrace
  interactionReference := CallGuarantee
  effectPaths := ReferenceGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vlen.ARM64
