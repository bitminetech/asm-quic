import Proofs.Baseline
import Models.QuicVput2X86_64
import Reference.QuicVput2

namespace Quic.Vput2.X86_64
open X86

/-- This total-memory model does not prove OS mappings or permissions. The
    caller and loader must establish those separately for these regions. -/
def inputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rdi, 8⟩
def outputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsi, 8⟩
def returnRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsp, 8⟩
def codeRegion (base : Val) : Quic.Baseline.Region := ⟨base, 19⟩

def ScopedEntry (base : Val) (s : Cpu) : Prop :=
  s.rip = base ∧ s.ms = none ∧
  (inputRegion s).Valid ∧ (outputRegion s).Valid ∧ (returnRegion s).Valid ∧ (codeRegion base).Valid ∧
  (inputRegion s).Disjoint (outputRegion s) ∧ (codeRegion base).Disjoint (outputRegion s) ∧
  s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧
  (∀ i j, i < 8 → j < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) ∧
  (s.mem.readSize .q s.regs.rdi).toNat < 16384 ∧
  canonical (s.mem.readSize .q s.regs.rsp) = true

def final (base : Val) (s : Cpu) : Cpu := runP (program base) 8 s

def ReferenceGuarantee : Prop := ∀ base s value (bound : value.toNat < 16384), ScopedEntry base s →
  s.mem.readSize .q s.regs.rdi = value.toBitVec →
  (final base s).mem = writeBytes s.mem s.regs.rsi ((encode value bound).map UInt8.toBitVec)

def FrameGuarantee : Prop := ∀ base s, ScopedEntry base s → ∀ a,
  a ≠ s.regs.rsi → a ≠ s.regs.rsi + 1 →
  (final base s).mem.read a = s.mem.read a

def CallGuarantee : Prop := ∀ base s, ScopedEntry base s →
  (final base s).regs = {s.regs with rax := 0, rcx := s.mem.readSize .q s.regs.rdi, rsp := s.regs.rsp + 8} ∧ (final base s).rip = s.mem.readSize .q s.regs.rsp ∧
  (final base s).ms = none

/-- Projection of the eight fixed instruction PCs and the architectural data
    addresses; microarchitectural timing and OS permissions are external. -/
def observations (base : Val) (s : Cpu) : List Val × List Val :=
  (offsets.map (fun off => base + BitVec.ofNat 64 off),
   [s.regs.rdi, s.regs.rsi, s.regs.rsi + 1, s.regs.rsp])

def PublicEquivalent (b₁ b₂ : Val) (s₁ s₂ : Cpu) : Prop :=
  b₁ = b₂ ∧ s₁.regs.rdi = s₂.regs.rdi ∧ s₁.regs.rsi = s₂.regs.rsi ∧
  s₁.regs.rsp = s₂.regs.rsp

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, ScopedEntry b₁ s₁ → ScopedEntry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ → observations b₁ s₁ = observations b₂ s₂

def Coverage : Prop := offsets.length = 8 ∧ instructions.length = 8 ∧ bytes.length = 19

def Execution : Prop := ∀ base s, ScopedEntry base s → final base s = execute s

/-- Leaf operations have no calls or external modeled effects; the exact
    memory frame and call guarantees witness those inapplicable clauses. -/
def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := CallGuarantee
  sufficientCapacity := FrameGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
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
end Quic.Vput2.X86_64
