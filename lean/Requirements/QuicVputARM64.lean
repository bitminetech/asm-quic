import Proofs.Baseline
import Models.QuicVputARM64
import Requirements.QuicVput

namespace Quic.Vput.ARM64
open Arm64

def value (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)
def available (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x1)
def output (s : State) : BitVec 64 := s.readReg64 .x2

structure Entry (base : BitVec 64) (s : State) : Prop where
  running : s.status = .Running
  entryPC : s.pc = base
  image : HasImage base s.mem
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  availableAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (output s).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  availableExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  outputExtent : (output s).toNat + 16 ≤ 2 ^ 64
  imageExtent : base.toNat + 128 ≤ 2 ^ 64
  valueReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  availableReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  writable : s.mem.canWrite (output s) 16 = true
  valueBound : (value s).toNat < 2 ^ 62
  inputOutput : ∀ i j, i < 8 → j < 16 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j
  availableOutput : ∀ i j, i < 8 → j < 16 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 16 → j < 128 →
    output s + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackAligned : s.sp.toNat % 16 = 0

def fuel (s : State) : Nat :=
  let w := widthClass (value s)
  let beforeCapacity := if w = 1 then 4 else if w = 2 then 8 else if w = 4 then 13 else 14
  beforeCapacity + if fits (value s) (available s) then 8 + 5 * w else 5

def final (base : BitVec 64) (s : State) := run (program base) (fuel s) s

def TerminationGuarantee : Prop := ∀ base s, Entry base s → (final base s).isSome

def ReferenceGuarantee : Prop := ∀ base s (entry : Entry base s) t trace,
  final base s = some (t, trace) →
  match result (UInt64.ofBitVec (value s)) (UInt64.ofBitVec (available s)) entry.valueBound with
  | .error status => t.readReg64 .x0 = status.toBitVec ∧ t.mem = s.mem
  | .ok wire =>
    t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = BitVec.ofNat 64 wire.length ∧
    (∀ i (h : i < wire.length), t.mem.read8 (wireAddress (output s) i) = wire[i].toBitVec)

def FrameGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) → ∀ a,
  (∀ i < 8 + widthClass (value s), a ≠ output s + BitVec.ofNat 64 i) →
  t.mem.read8 a = s.mem.read8 a

def CallGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) →
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.trace = s.trace ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i)

def PublicEquivalent (b₁ b₂ : BitVec 64) (s₁ s₂ : State) : Prop :=
  b₁ = b₂ ∧ s₁.readReg64 .x0 = s₂.readReg64 .x0 ∧
  s₁.readReg64 .x1 = s₂.readReg64 .x1 ∧ output s₁ = output s₂ ∧
  s₁.readReg64 .lr = s₂.readReg64 .lr ∧
  widthClass (value s₁) = widthClass (value s₂) ∧ available s₁ = available s₂

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ →
  (final b₁ s₁).map Prod.snd = (final b₂ s₂).map Prod.snd

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes
  referenceStatus := ReferenceGuarantee
  sufficientCapacity := TerminationGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
  rollback := ReferenceGuarantee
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

end Quic.Vput.ARM64
