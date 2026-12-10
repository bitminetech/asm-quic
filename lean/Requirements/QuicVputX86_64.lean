import Proofs.Baseline
import Models.QuicVputX86_64
import Requirements.QuicVput

namespace Quic.Vput.X86_64
open X86

def value (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def available (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi

/-- The loader supplies permissions for the scoped accesses outside the total-memory model. -/
structure Entry (base : Val) (s : Cpu) : Prop where
  running : s.ms = none
  entryPC : s.rip = base
  image : memoryImage base s.mem = bytes
  inputRegion : (Quic.Baseline.Region.mk s.regs.rdi 8).Valid
  availableRegion : (Quic.Baseline.Region.mk s.regs.rsi 8).Valid
  outputRegion : (Quic.Baseline.Region.mk s.regs.rdx 16).Valid
  returnRegion : (Quic.Baseline.Region.mk s.regs.rsp 8).Valid
  codeRegion : (Quic.Baseline.Region.mk base bytes.length).Valid
  inputOutput : (Quic.Baseline.Region.mk s.regs.rdi 8).Disjoint ⟨s.regs.rdx, 16⟩
  availableOutput : (Quic.Baseline.Region.mk s.regs.rsi 8).Disjoint ⟨s.regs.rdx, 16⟩
  returnOutput : (Quic.Baseline.Region.mk s.regs.rsp 8).Disjoint ⟨s.regs.rdx, 16⟩
  codeOutput : (Quic.Baseline.Region.mk base bytes.length).Disjoint ⟨s.regs.rdx, 16⟩
  inputAligned : s.regs.rdi.toNat % 8 = 0
  availableAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  valueBound : (value s).toNat < 2 ^ 62
  canonicalCode : ∀ off ∈ sites, canonical (base + BitVec.ofNat 64 off) = true
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true

def fuel (s : Cpu) : Nat :=
  let w := widthClass (value s)
  let beforeCapacity := if w = 1 then 4 else if w = 2 then 8 else if w = 4 then 12 else 14
  beforeCapacity + if fits (value s) (available s) then 5 + 5 * w else 4

def final (base : Val) (s : Cpu) := run base (fuel s) s

def TerminationGuarantee : Prop := ∀ base s, Entry base s → (final base s).isSome

def ReferenceGuarantee : Prop := ∀ base s (entry : Entry base s) t trace,
  final base s = some (t, trace) →
  match result (UInt64.ofBitVec (value s)) (UInt64.ofBitVec (available s)) entry.valueBound with
  | .error status => t.regs.rax = status.toBitVec ∧ t.mem = s.mem
  | .ok wire =>
    t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 wire.length ∧
    (∀ i (h : i < wire.length), t.mem.read (wireAddress s.regs.rdx i) = wire[i].toBitVec)

def FrameGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) → ∀ a,
  (∀ i < 8 + widthClass (value s), a ≠ s.regs.rdx + BitVec.ofNat 64 i) →
  t.mem.read a = s.mem.read a

def CallGuarantee : Prop := ∀ base s, Entry base s → ∀ t trace,
  final base s = some (t, trace) →
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
  t.regs = {s.regs with rax := t.regs.rax, rcx := t.regs.rcx, r8 := t.regs.r8,
                        rsp := s.regs.rsp + 8}

def PublicEquivalent (b₁ b₂ : Val) (s₁ s₂ : Cpu) : Prop :=
  b₁ = b₂ ∧ s₁.regs.rdi = s₂.regs.rdi ∧ s₁.regs.rsi = s₂.regs.rsi ∧
  s₁.regs.rdx = s₂.regs.rdx ∧ s₁.regs.rsp = s₂.regs.rsp ∧
  s₁.mem.readSize .q s₁.regs.rsp = s₂.mem.readSize .q s₂.regs.rsp ∧
  widthClass (value s₁) = widthClass (value s₂) ∧ available s₁ = available s₂

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ →
  (final b₁ s₁).map Prod.snd = (final b₂ s₂).map Prod.snd

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := ReferenceGuarantee
  sufficientCapacity := TerminationGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
  rollback := ReferenceGuarantee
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
  memoryOrdering := CallGuarantee
  terminationAndBounds := TerminationGuarantee
  progressAssumptions := TerminationGuarantee
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := PublicTrace
  interactionReference := CallGuarantee
  effectPaths := ReferenceGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vput.X86_64
