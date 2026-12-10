import Proofs.Baseline
import Requirements.QuicGet24X86Trace

namespace Quic.Get24.X86_64

open X86

/-- SysV x86-64 entry and external permission assumptions. The accessible
regions do not wrap. Permissions and loaded bytes are environmental premises,
not properties enforced by x86lean's total memory. -/
structure EqualEntry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  entry : Entry s base readable writable executable
  inputExtent : (Quic.Baseline.Region.mk s.regs.rdi 3).Valid
  outputExtent : (Quic.Baseline.Region.mk s.regs.rsi 8).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid

/-- Input value specified independently by ETHLIB. -/
def referenceValue (s : Cpu) : Val := BitVec.ofNat 64 (Quic.Get24.reference
  (UInt8.ofBitVec (s.mem.read s.regs.rdi))
  (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
  (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2))))

def StatusGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).ms = none

def ReferenceGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem.readSize .q s.regs.rsi = referenceValue s

def PriorIndependent : Prop := ∀ s t bs bt r w x, EqualEntry s bs r w x → EqualEntry t bt r w x →
  referenceValue s = referenceValue t →
  (call s).mem.readSize .q s.regs.rsi = (call t).mem.readSize .q t.regs.rsi

/-- Exact ordinary-memory effect. The model exposes no calls, allocations,
releases, queues, atomics, external events, or asynchronous handoffs. -/
def ExactEffect : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) ∧
  ambient (call s) = ambient s

def AccessAndFrame : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.regs.rsi + BitVec.ofNat 64 i) →
    (call s).mem.read address = s.mem.read address)

def CallGuarantee : Prop := ∀ s base r w x, EqualEntry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
  (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
  nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s

def TenFetchedSteps : Prop := ∀ s base r w x, EqualEntry s base r w x →
  runFetched base s 10 = some (call s)

def PublicTrace : Prop := ∀ s t base r w x, EqualEntry s base r w x → EqualEntry t base r w x →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  modeledTrace s = modeledTrace t ∧ (modeledTrace s).length = 10

def TraceCoverage : Prop := ∀ s base r w x, EqualEntry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rsp ∧
  (modeledTrace s).length = 10

/-- Target-specific candidate. The instruction-level timing model covers
architectural control and addresses only, not physical timing. Loader and
permission premises must be established externally. ExactEffect witnesses the
inapplicable resource, rollback and external-effect clauses for this leaf;
that interpretation is subject to independent baseline review. -/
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
  terminationAndBounds := TenFetchedSteps
  progressAssumptions := TenFetchedSteps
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

end Quic.Get24.X86_64
