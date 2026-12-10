import Proofs.Baseline
import Models.QuicRecordAtX86_64
import Expected.QuicRecordAtLayout

namespace Quic.RecordAt.X86_64

open X86

structure EqualEntry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  indexAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  inputExtent : (Quic.Baseline.Region.mk s.regs.rdi 2216).Valid
  indexExtent : (Quic.Baseline.Region.mk s.regs.rsi 8).Valid
  outputExtent : (Quic.Baseline.Region.mk s.regs.rdx 8).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid
  inputReadable : ∀ i, i < 2216 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  indexReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rdx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 2216 → j < 8 →
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputIndex : ∀ i j, i < 8 → j < 8 →
    s.regs.rsi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < byteImage.length → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j

  fields : RingLayout (s.mem.readSize .q (s.regs.rdi + 0x890))
    (s.mem.readSize .q (s.regs.rdi + 0x8a0))
    (s.mem.readSize .q (s.regs.rdi + 0x898))
    (s.mem.readSize .q s.regs.rsi)

def referenceValue (s : Cpu) : Val :=
  (offset (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x890)))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x8a0)))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x898)))
    (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi))).toBitVec

def expectedTrace (base input index output stack : Val) : List TraceEvent :=
  [(base, some (input + 0x8a0, 8), none), (base + 7, some (index, 8), none),
   (base + 10, none, none), (base + 13, some (input + 0x898, 8), none),
   (base + 20, none, none), (base + 24, none, none),
   (base + 28, some (input + 0x890, 8), none), (base + 35, none, some (output, 8)),
   (base + 38, none, none), (base + 40, some (stack, 8), none)]

def StatusGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).ms = none
def ReferenceGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem.readSize .q s.regs.rdx = referenceValue s
def PriorIndependent : Prop := ∀ s t bs bt r w x, EqualEntry s bs r w x → EqualEntry t bt r w x →
  referenceValue s = referenceValue t →
  (call s).mem.readSize .q s.regs.rdx = (call t).mem.readSize .q t.regs.rdx
def ExactEffect : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem = s.mem.writeSize .q s.regs.rdx (referenceValue s) ∧ ambient (call s) = ambient s
def AccessAndFrame : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.regs.rdx + BitVec.ofNat 64 i) →
    (call s).mem.read address = s.mem.read address)
def CallGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
  (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
  nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s
def FetchedSteps : Prop := ∀ s base r w x, EqualEntry s base r w x →
  runFetched base s 10 = some (call s)
def PublicTrace : Prop := ∀ s t base r w x, EqualEntry s base r w x → EqualEntry t base r w x →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  modeledTrace s = modeledTrace t ∧ (modeledTrace s).length = 10
def TraceCoverage : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp ∧
  (modeledTrace s).length = 10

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

end Quic.RecordAt.X86_64
