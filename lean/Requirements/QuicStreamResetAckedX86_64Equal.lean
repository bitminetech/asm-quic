import Proofs.Baseline
import Models.QuicStreamResetAckedX86_64
import Reference.QuicStreamResetAcked

namespace Quic.StreamResetAcked.X86_64

open X86

structure EqualEntry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  flagsAligned : s.regs.rdi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  flagsExtent : (Quic.Baseline.Region.mk s.regs.rdi 8).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid
  flagsReadable : ∀ i, i < 8 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  flagsWritable : ∀ i, i < 8 → writable (s.regs.rdi + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  flagsStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdi + BitVec.ofNat 64 j
  flagsCode : ∀ i j, i < byteImage.length → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.rdi + BitVec.ofNat 64 j

def referenceValue (s : Cpu) : Val :=
  Quic.StreamResetAcked.mark (s.mem.readSize .q s.regs.rdi)

def expectedTrace (base flags stack : Val) : List TraceEvent :=
  [(base, some (flags, 8), some (flags, 8)), (base + 4, none, none), (base + 6, some (stack, 8), none)]

def StatusGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = Quic.StreamResetAcked.status ∧ (call s).ms = none
def ReferenceGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem.readSize .q s.regs.rdi = referenceValue s
def PriorIndependent : Prop := ∀ s t bs bt r w x, EqualEntry s bs r w x → EqualEntry t bt r w x →
  referenceValue s = referenceValue t →
  (call s).mem.readSize .q s.regs.rdi = (call t).mem.readSize .q t.regs.rdi
def ExactEffect : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem = s.mem.writeSize .q s.regs.rdi (referenceValue s) ∧ ambient (call s) = ambient s
def AccessAndFrame : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsp ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.regs.rdi + BitVec.ofNat 64 i) →
    (call s).mem.read address = s.mem.read address)
def CallGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = Quic.StreamResetAcked.status ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
  (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
  nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s
def FetchedSteps : Prop := ∀ s base r w x, EqualEntry s base r w x →
  runFetched base s 3 = some (call s)
def PublicTrace : Prop := ∀ s t base r w x, EqualEntry s base r w x → EqualEntry t base r w x →
  s.regs.rdi = t.regs.rdi → s.regs.rsp = t.regs.rsp →
  modeledTrace s = modeledTrace t ∧ (modeledTrace s).length = 3
def TraceCoverage : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsp ∧
  (modeledTrace s).length = 3

def equalRequirements : Quic.Baseline.Requirements where
  image := byteImage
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
  terminationAndBounds := FetchedSteps
  progressAssumptions := FetchedSteps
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

end Quic.StreamResetAcked.X86_64
