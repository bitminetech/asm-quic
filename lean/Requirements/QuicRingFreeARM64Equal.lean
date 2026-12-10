import Proofs.Baseline
import Models.QuicRingFreeARM64
import Reference.QuicRingFree

namespace Quic.RingFree.ARM64

open Arm64

structure EqualEntry (base : BitVec 64) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  inputAligned : (s.readReg64 (.gpr 0)).toNat % 8 = 0
  outputAligned : (s.readReg64 (.gpr 1)).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  inputExtent : (Quic.Baseline.Region.mk (s.readReg64 (.gpr 0)) 2224).Valid
  outputExtent : (Quic.Baseline.Region.mk (s.readReg64 (.gpr 1)) 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base 28).Valid
  readCount : s.mem.canRead (s.readReg64 (.gpr 0) + 0x8a8) 8 = true
  readCapacity : s.mem.canRead (s.readReg64 (.gpr 0) + 0x898) 8 = true
  writable : s.mem.canWrite (s.readReg64 (.gpr 1)) 8 = true
  outputInput : ∀ i, i < 8 → ∀ j, j < 2224 →
    s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 0) + BitVec.ofNat 64 j
  outputCode : ∀ i, i < 8 → ∀ j, j < 28 →
    s.readReg64 (.gpr 1) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def referenceValue (s : State) : BitVec 64 :=
  (Quic.RingFree.available
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 (.gpr 0) + 0x8a8)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 (.gpr 0) + 0x898)))).toBitVec

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def expectedTrace (base input output : BitVec 64) : List TraceEvent :=
  [(base, some (input + 0x8a8, 8), none),
   (base + 4, some (input + 0x898, 8), none),
   (base + 8, none, none), (base + 12, none, none),
   (base + 16, none, some (output, 8)), (base + 20, none, none),
   (base + 24, none, none)]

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
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 →
    (executeDecoded base s).regs.read i = s.regs.read i) ∧
  ambient (executeDecoded base s) = ambient s

def SevenFetchedSteps : Prop := ∀ base s, EqualEntry base s →
  CountedSteps (program base) 7 s (executeDecoded base s)

def PublicTrace : Prop := ∀ base s t, EqualEntry base s → EqualEntry base t →
  s.readReg64 (.gpr 0) = t.readReg64 (.gpr 0) →
  s.readReg64 (.gpr 1) = t.readReg64 (.gpr 1) →
  modeledTrace base s = modeledTrace base t ∧ (modeledTrace base s).length = 7

def TraceCoverage : Prop := ∀ base s, EqualEntry base s →
  modeledTrace base s = expectedTrace base (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) ∧
  (modeledTrace base s).length = 7

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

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
  terminationAndBounds := SevenFetchedSteps
  progressAssumptions := SevenFetchedSteps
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

end Quic.RingFree.ARM64
