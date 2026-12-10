import Proofs.Baseline
import Models.QuicPut16X86_64
import Reference.QuicPut16

namespace Quic.Put16.X86_64
open X86

def inputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rdi, 8⟩
def outputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsi, 2⟩
def returnRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsp, 8⟩
def codeRegion (base : Val) : Quic.Baseline.Region := ⟨base, 12⟩

/-- Total-memory semantics; caller and loader establish actual permissions,
ordinary live storage, race freedom and the platform ABI. -/
structure Entry (base : Val) (s : Cpu) : Prop where
  ip : s.rip = base
  live : s.ms = none
  image : memoryImage base s.mem = bytes
  inputValid : (inputRegion s).Valid
  outputValid : (outputRegion s).Valid
  returnValid : (returnRegion s).Valid
  codeValid : (codeRegion base).Valid
  inputOutput : (inputRegion s).Disjoint (outputRegion s)
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  codeOutput : ∀ i j, i < bytes.length → j < 2 →
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  stackOutput : ∀ i j, i < 8 → j < 2 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  target : canonical (s.mem.readSize .q s.regs.rsp) = true

def final (_base : Val) (s : Cpu) : Cpu := execute s

def outputBytes (base : Val) (s : Cpu) : List (BitVec 8) :=
  [(final base s).mem.read s.regs.rsi, (final base s).mem.read (s.regs.rsi + 1)]

def ReferenceGuarantee : Prop := ∀ base s, Entry base s →
  outputBytes base s = (Quic.Put16.reference (UInt64.ofNat (s.mem.readSize .q s.regs.rdi).toNat)).toList.map UInt8.toBitVec

def PriorIndependent : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  s₁.mem.readSize .q s₁.regs.rdi = s₂.mem.readSize .q s₂.regs.rdi →
  outputBytes b₁ s₁ = outputBytes b₂ s₂

def FrameGuarantee : Prop := ∀ base s, Entry base s → ∀ a,
  a ≠ s.regs.rsi → a ≠ s.regs.rsi + 1 → (final base s).mem.read a = s.mem.read a

def CallGuarantee : Prop := ∀ base s, Entry base s →
  (final base s).rip = s.mem.readSize .q s.regs.rsp ∧
  (final base s).regs.rsp = s.regs.rsp + 8 ∧ (final base s).regs.rax = 0 ∧
  (final base s).ms = none ∧
  (final base s).regs.rbx = s.regs.rbx ∧ (final base s).regs.rbp = s.regs.rbp ∧
  (final base s).regs.r12 = s.regs.r12 ∧ (final base s).regs.r13 = s.regs.r13 ∧
  (final base s).regs.r14 = s.regs.r14 ∧ (final base s).regs.r15 = s.regs.r15

def Execution : Prop := ∀ base s, Entry base s → runFetched base s 5 = some (final base s)

/-- Static architectural projection; relation to actual observations and
microarchitectural timing requires the stated model and target bridges. -/
def observations (base : Val) (s : Cpu) : List Val × List Val :=
  (offsets.map (fun off => base + BitVec.ofNat 64 off), [s.regs.rdi, s.regs.rsi, s.regs.rsp])

def PublicEquivalent (b₁ b₂ : Val) (s₁ s₂ : Cpu) : Prop :=
  b₁ = b₂ ∧ s₁.regs.rdi = s₂.regs.rdi ∧ s₁.regs.rsi = s₂.regs.rsi ∧ s₁.regs.rsp = s₂.regs.rsp

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ → observations b₁ s₁ = observations b₂ s₂

def Coverage : Prop := offsets.length = 5 ∧ instructions.length = 5 ∧ bytes.length = 12

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := CallGuarantee
  sufficientCapacity := FrameGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := PriorIndependent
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
  memoryOrdering := Execution
  terminationAndBounds := Execution
  progressAssumptions := Execution
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := Coverage
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := Coverage
  interactionReference := FrameGuarantee
  effectPaths := FrameGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements
end Quic.Put16.X86_64
