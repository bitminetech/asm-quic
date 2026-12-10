import Proofs.Baseline
import Models.QuicNonceX86_64
import Reference.QuicNonce

namespace Quic.Nonce.X86_64
open X86

structure Entry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  keysAligned : s.regs.rdi.toNat % 8 = 0
  numberAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  keysExtent : (Quic.Baseline.Region.mk s.regs.rdi 48).Valid
  numberExtent : (Quic.Baseline.Region.mk s.regs.rsi 8).Valid
  outputExtent : (Quic.Baseline.Region.mk s.regs.rdx 16).Valid
  stackExtent : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeExtent : (Quic.Baseline.Region.mk base byteImage.length).Valid
  keysReadable : ∀ i, i < 48 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  numberReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 16 → writable (s.regs.rdx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  outputKeys : ∀ i j, i < 48 → j < 16 →
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputNumber : ∀ i j, i < 8 → j < 16 →
    s.regs.rsi + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputStack : ∀ i j, i < 8 → j < 16 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < byteImage.length → j < 16 →
    base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j

def iv (s : Cpu) : Vector UInt8 12 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (s.regs.rdi + BitVec.ofNat 64 (16 + i.val)))

def number (s : Cpu) : UInt64 := UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi)

def expectedTrace (base keys pn output stack : Val) : List TraceEvent :=
  [(base, some (keys + 16, 8), none), (base + 4, some (keys + 24, 4), none),
   (base + 7, some (pn, 8), none), (base + 10, none, none),
   (base + 13, none, none), (base + 16, none, none), (base + 20, none, none),
   (base + 23, none, none), (base + 27, none, none), (base + 30, none, some (output, 8)),
   (base + 33, none, some (output + 8, 4)), (base + 36, none, some (output + 12, 4)),
   (base + 43, none, none), (base + 45, some (stack, 8), none)]

def Result : Prop := ∀ s base r w x, Entry s base r w x →
  ∀ i : Fin 16, (call s).mem.read (s.regs.rdx + BitVec.ofNat 64 i.val) =
    (outputByte (iv s) (number s) i).toBitVec

def PriorIndependent : Prop := ∀ s t bs bt r w x, Entry s bs r w x → Entry t bt r w x →
  iv s = iv t → number s = number t → ∀ i : Fin 16,
  (call s).mem.read (s.regs.rdx + BitVec.ofNat 64 i.val) =
    (call t).mem.read (t.regs.rdx + BitVec.ofNat 64 i.val)

def Frame : Prop := ∀ s base r w x, Entry s base r w x →
  ∀ address, (∀ i, i < 16 → address ≠ s.regs.rdx + BitVec.ofNat 64 i) →
  (call s).mem.read address = s.mem.read address

def ABI : Prop := ∀ s base r w x, Entry s base r w x →
  (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
  (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
  nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s

def Fetched : Prop := ∀ s base r w x, Entry s base r w x →
  runFetched base s 14 = some (call s)

def Trace : Prop := ∀ s base r w x, Entry s base r w x →
  modeledTrace s = expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp

def PublicTrace : Prop := ∀ s t base r w x, Entry s base r w x → Entry t base r w x →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp → modeledTrace s = modeledTrace t

def requirements : Quic.Baseline.Requirements where
  image := byteImage
  referenceStatus := ABI
  sufficientCapacity := ABI
  referenceOutput := Result
  priorContentsIndependent := PriorIndependent
  rollback := Frame
  commitPropagation := Frame
  memoryBounds := Trace ∧ Frame
  resourceOwnership := Frame
  lifetime := Frame
  noBorrowedPendingAccess := Frame
  cancellationSafety := Frame
  noDoubleRelease := Frame
  transferredObligations := Frame
  calleePreconditions := Fetched
  callingConvention := ABI
  concurrency := Frame
  memoryOrdering := Frame
  terminationAndBounds := Fetched
  progressAssumptions := Fetched
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := Trace
  permittedDisclosure := Result ∧ Frame
  otherTimingClaims := Trace
  interactionReference := Frame
  effectPaths := Frame
  queuedOwnership := Frame
  integrationClaims := Frame

def EqualExpected : Prop := Quic.Baseline.Equal requirements
end Quic.Nonce.X86_64
