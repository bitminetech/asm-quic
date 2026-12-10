import Proofs.Baseline
import Models.QuicRingFreeX86_64
import Reference.QuicRingFree

namespace Quic.RingFree.X86_64

open X86

structure EqualEntry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  inputExtent : (Quic.Baseline.Region.mk s.regs.rdi 2224).Valid
  outputExtent : (Quic.Baseline.Region.mk s.regs.rsi 8).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid
  inputReadable : ∀ i, i < 2224 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rsi + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 2224 → j < 8 →
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < byteImage.length → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

def referenceValue (s : Cpu) : Val :=
  (Quic.RingFree.available (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x8a8)))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x898)))).toBitVec

def expectedTrace (base input output stack : Val) : List TraceEvent :=
  [(base, some (input + 0x8a8, 8), none), (base + 7, some (input + 0x898, 8), none),
   (base + 14, none, none), (base + 17, none, none),
   (base + 20, none, some (output, 8)), (base + 23, none, none),
   (base + 25, some (stack, 8), none)]

def StatusGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).ms = none
def ReferenceGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem.readSize .q s.regs.rsi = referenceValue s
def PriorIndependent : Prop := ∀ s t bs bt r w x, EqualEntry s bs r w x → EqualEntry t bt r w x →
  referenceValue s = referenceValue t →
  (call s).mem.readSize .q s.regs.rsi = (call t).mem.readSize .q t.regs.rsi
def ExactEffect : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) ∧ ambient (call s) = ambient s
def AccessAndFrame : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.regs.rsi + BitVec.ofNat 64 i) →
    (call s).mem.read address = s.mem.read address)
def CallGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
  (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
  nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s
def SevenFetchedSteps : Prop := ∀ s base r w x, EqualEntry s base r w x →
  runFetched base s 7 = some (call s)
def PublicTrace : Prop := ∀ s t base r w x, EqualEntry s base r w x → EqualEntry t base r w x →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  modeledTrace s = modeledTrace t ∧ (modeledTrace s).length = 7
def TraceCoverage : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp ∧
  (modeledTrace s).length = 7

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

end Quic.RingFree.X86_64
