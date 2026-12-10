import Proofs.Baseline
import Models.QuicGet24ARM64
import Reference.QuicGet24

namespace Quic.Get24.ARM64

open Arm64

/-- Fixed caller and loader conditions, including actual model permissions. -/
structure EqualEntry (base : BitVec 64) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  inputAligned : (s.readReg64 (.gpr 0)).toNat % 8 = 0
  outputAligned : (s.readReg64 (.gpr 1)).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  inputExtent : (Quic.Baseline.Region.mk (s.readReg64 (.gpr 0)) 3).Valid
  outputExtent : (Quic.Baseline.Region.mk (s.readReg64 (.gpr 1)) 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base 36).Valid
  read0 : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true
  read1 : s.mem.canRead (s.readReg64 (.gpr 0) + 1) 1 = true
  read2 : s.mem.canRead (s.readReg64 (.gpr 0) + 2) 1 = true
  writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true
  outputInput : ∀ i, i < 8 → ∀ j, j < 3 →
    s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 0) + BitVec.ofNat 64 j
  outputCode : ∀ i, i < 8 → ∀ j, j < 36 →
    s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def referenceValue (s : State) : BitVec 64 := BitVec.ofNat 64 (Quic.Get24.reference
  (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0))))
  (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 1)))
  (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0) + 2))))

def StatusGuarantee : Prop := ∀ base s, EqualEntry base s →
  (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧ (executeDecoded base s).status = .Running

def ReferenceGuarantee : Prop := ∀ base s, EqualEntry base s →
  (executeDecoded base s).mem.read64 (s.readReg64 (.gpr 1)) = referenceValue s

def PriorIndependent : Prop := ∀ b c s t, EqualEntry b s → EqualEntry c t →
  referenceValue s = referenceValue t →
  (executeDecoded b s).mem.read64 (s.readReg64 (.gpr 1)) =
    (executeDecoded c t).mem.read64 (t.readReg64 (.gpr 1))

def ExactEffect : Prop := ∀ base s, EqualEntry base s →
  (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1)) (referenceValue s) ∧
  ambient (executeDecoded base s) = ambient s

def AccessAndFrame : Prop := ∀ base s, EqualEntry base s →
  modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.readReg64 (.gpr 1) + BitVec.ofNat 64 i) →
    (executeDecoded base s).mem.read8 address = s.mem.read8 address)

def CallGuarantee : Prop := ∀ base s, EqualEntry base s →
  (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧
  (executeDecoded base s).pc = s.readReg64 (.gpr 30) ∧
  (executeDecoded base s).sp = s.sp ∧ (executeDecoded base s).status = .Running ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 4 →
    (executeDecoded base s).regs.read i = s.regs.read i) ∧
  ambient (executeDecoded base s) = ambient s

def NineFetchedSteps : Prop := ∀ base s, EqualEntry base s →
  CountedSteps (program base) 9 s (executeDecoded base s)

def PublicTrace : Prop := ∀ base s t, EqualEntry base s → EqualEntry base t →
  s.readReg64 (.gpr 0) = t.readReg64 (.gpr 0) →
  s.readReg64 (.gpr 1) = t.readReg64 (.gpr 1) →
  modeledTrace base s = modeledTrace base t ∧ (modeledTrace base s).length = 9

def TraceCoverage : Prop := ∀ base s, EqualEntry base s →
  modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) ∧
  (modeledTrace base s).length = 9

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

/-- Candidate baseline. The modeled observations concern architectural
control and addresses, not physical timing. Loader correctness, permissions,
external ownership, and the interpretation of inapplicable resource clauses
remain explicit review obligations. -/
def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes
  referenceStatus := StatusGuarantee
  sufficientCapacity := StatusGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := PriorIndependent
  rollback := ExactEffect
  commitPropagation := ExactEffect
  memoryBounds := AccessAndFrame
  resourceOwnership := ExactEffect
  lifetime := ExactEffect
  noBorrowedPendingAccess := ExactEffect
  cancellationSafety := ExactEffect
  noDoubleRelease := ExactEffect
  transferredObligations := ExactEffect
  calleePreconditions := ExactEffect
  callingConvention := CallGuarantee
  concurrency := AccessAndFrame
  memoryOrdering := ExactEffect
  terminationAndBounds := NineFetchedSteps
  progressAssumptions := NineFetchedSteps
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := TraceCoverage
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := TraceCoverage
  interactionReference := ExactEffect
  effectPaths := ExactEffect
  queuedOwnership := ExactEffect
  integrationClaims := ExactEffect

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Get24.ARM64
