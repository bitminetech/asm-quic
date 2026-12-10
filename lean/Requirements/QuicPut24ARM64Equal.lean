import Proofs.Baseline
import Requirements.QuicPut24ARM64Contract

namespace Quic.Put24.ARM64

open Arm64

/-- Concrete machine propositions used by the target baseline. -/
def StatusGuarantee : Prop := ∀ base s, ScopedEntry base s → (execute base s).readReg64 .x0 = 0

def ReferenceGuarantee : Prop := ∀ base s, ScopedEntry base s →
  resultBytes (execute base s) (s.readReg64 .x1) =
    encode (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)

def PriorIndependent : Prop := ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
  s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0) →
  resultBytes (execute base₁ s₁) (s₁.readReg64 .x1) =
    resultBytes (execute base₂ s₂) (s₂.readReg64 .x1)

def ExactAndEffectFree : Prop := ∀ base s, ScopedEntry base s →
  execute base s = expectedState s ∧ (execute base s).trace = s.trace

def AccessAndFrame : Prop := ∀ base s, ScopedEntry base s →
  ((prefixState base s 0).mem.canRead ((prefixState base s 0).readReg64 .x0) 4 = true ∧
   (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true ∧
   (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true ∧
   (prefixState base s 5).mem.canWrite ((prefixState base s 5).readReg64 .x1 + 2) 1 = true) ∧
  (∀ a, a ≠ s.readReg64 .x1 → a ≠ s.readReg64 .x1 + 1 → a ≠ s.readReg64 .x1 + 2 →
    (execute base s).mem.read8 a = s.mem.read8 a) ∧
  (instructionObservations base s).flatMap (fun x => x.getD []) = observations base s ∧
  (instructionObservations base s).map Option.isSome = List.replicate 8 true

def CallGuarantee : Prop := ∀ base s, ScopedEntry base s →
  (execute base s).readReg64 .x0 = 0 ∧ (execute base s).pc = s.readReg64 .lr ∧
  (execute base s).sp = s.sp ∧ (execute base s).status = .Running ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → (execute base s).regs.read i = s.regs.read i)

def EightSteps : Prop := ∀ base s, ScopedEntry base s → ∃ final,
  Steps (program base) 8 s final ∧ final = expectedState s

def PublicTrace : Prop := ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
  PublicEquivalent base₁ s₁ base₂ s₂ → observations base₁ s₁ = observations base₂ s₂

def InstructionCoverage : Prop := ∀ base s,
  (instructionObservations base s).map Option.isSome = List.replicate 8 true

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

/-- The fixed leaf has no failure path, callees, external effects or owned
resources. For those inapplicable clauses the concrete witness is the exact,
effect-free final state. External ownership, timing and loading assumptions
are stated in docs/models/arm64.md and are not inferred from these terms. -/
def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes
  referenceStatus := StatusGuarantee
  sufficientCapacity := StatusGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := PriorIndependent
  rollback := StatusGuarantee
  commitPropagation := ExactAndEffectFree
  memoryBounds := AccessAndFrame
  resourceOwnership := ExactAndEffectFree
  lifetime := ExactAndEffectFree
  noBorrowedPendingAccess := ExactAndEffectFree
  cancellationSafety := ExactAndEffectFree
  noDoubleRelease := ExactAndEffectFree
  transferredObligations := ExactAndEffectFree
  calleePreconditions := ExactAndEffectFree
  callingConvention := CallGuarantee
  concurrency := AccessAndFrame
  memoryOrdering := ExactAndEffectFree
  terminationAndBounds := EightSteps
  progressAssumptions := EightSteps
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := InstructionCoverage
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := InstructionCoverage
  interactionReference := ExactAndEffectFree
  effectPaths := ExactAndEffectFree
  queuedOwnership := ExactAndEffectFree
  integrationClaims := ExactAndEffectFree

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Put24.ARM64
