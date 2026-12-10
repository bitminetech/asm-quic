import Models.QuicVgetX86_64
import Requirements.QuicVget

namespace Quic.Vget.X86_64

open X86

def input (s : Cpu) : Word := s.regs.rdi
def availablePtr (s : Cpu) : Word := s.regs.rsi
def output (s : Cpu) : Word := s.regs.rdx
def available (s : Cpu) : Word := s.mem.readSize .q (availablePtr s)

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  wire : AlignedExtent (input s) (available s).toNat
  count : AlignedExtent (availablePtr s) 8
  out : AlignedExtent (output s) 16
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (output s) 16 base bytes.length
  separateInput : Apart (output s) 16 (input s) (available s).toNat
  separateCount : Apart (output s) 16 (availablePtr s) 8
  separateRet : Apart (output s) 16 s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalWire : ∀ i, i < (available s).toNat → canonical (relativeAddress (input s) i) = true
  canonicalCount : ∀ i, i < 8 → canonical (relativeAddress (availablePtr s) i) = true
  canonicalOut : ∀ i, i < 16 → canonical (relativeAddress (output s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def selectedWidth (s : Cpu) : Nat := width (available s) s.mem.read (input s)

def referenceMemory (s : Cpu) : Mem :=
  writeReference (available s) s.mem.read (input s) s.mem fun w v =>
    (s.mem.writeSize .q (output s) w).writeSize .q (relativeAddress (output s) 8) v

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let ret (off : Nat) : TraceEvent := (atSite off, some (s.regs.rsp, 8), none)
  path base (input s) (availablePtr s) (output s) (available s) (selectedWidth s)
    0 [3, 6] 8 [11, 14, 17, 23, 26, 29] [pure 71, ret 76]
    31 [34, 38] ([43, 46], [48]) 52 [56, 59, 62] 64 [pure 68, ret 70]

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ ambient t = ambient s ∧
  t.regs = {s.regs with
    rsp := s.regs.rsp + 8
    rcx := t.regs.rcx
    r8 := t.regs.r8
    r9 := t.regs.r9
    rax := statusWord (available s) s.mem.read (input s)}

def expectedSteps : Nat := 67

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
    NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  b₁ = b₂ → input s₁ = input s₂ → availablePtr s₁ = availablePtr s₂ →
  output s₁ = output s₂ → s₁.regs.rsp = s₂.regs.rsp →
  s₁.mem.readSize .q s₁.regs.rsp = s₂.mem.readSize .q s₂.regs.rsp →
  available s₁ = available s₂ → selectedWidth s₁ = selectedWidth s₂ →
  expectedTrace b₁ s₁ = expectedTrace b₂ s₂

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := Contract
  sufficientCapacity := Contract
  referenceOutput := Contract
  priorContentsIndependent := Contract
  rollback := Contract
  commitPropagation := Contract
  memoryBounds := Contract
  resourceOwnership := Contract
  lifetime := Contract
  noBorrowedPendingAccess := Contract
  cancellationSafety := Contract
  noDoubleRelease := Contract
  transferredObligations := Contract
  calleePreconditions := Contract
  callingConvention := Contract
  concurrency := Contract
  memoryOrdering := Contract
  terminationAndBounds := Contract
  progressAssumptions := Contract
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := Contract
  otherTimingClaims := PublicTrace
  interactionReference := Contract
  effectPaths := Contract
  queuedOwnership := Contract
  integrationClaims := Contract

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vget.X86_64
