import Proofs.Baseline
import Models.QuicVlenX86_64
import Reference.QuicVlen

namespace Quic.Vlen.X86_64
open X86

def inputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rdi, 8⟩
def outputRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsi, 8⟩
def returnRegion (s : Cpu) : Quic.Baseline.Region := ⟨s.regs.rsp, 8⟩
def codeRegion (base : Val) : Quic.Baseline.Region := ⟨base, 53⟩

/-- Mapping, permissions and immutable executable bytes are environmental
    obligations outside the total-memory ISA model. -/
def Entry (base : Val) (s : Cpu) : Prop :=
  s.rip = base ∧ s.ms = none ∧
  (inputRegion s).Valid ∧ (outputRegion s).Valid ∧
  (returnRegion s).Valid ∧ (codeRegion base).Valid ∧
  (inputRegion s).Disjoint (outputRegion s) ∧
  (codeRegion base).Disjoint (outputRegion s) ∧
  (returnRegion s).Disjoint (outputRegion s) ∧
  s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧
  s.regs.rsp.toNat % 16 = 8 ∧
  (s.mem.readSize .q s.regs.rdi).toNat < 2 ^ 62 ∧
  canonical (base + 47) = true ∧
  canonical (s.mem.readSize .q s.regs.rsp) = true

def fuel (s : Cpu) : Nat :=
  let v := (s.mem.readSize .q s.regs.rdi).toNat
  if v < 64 then 7 else if v < 16384 then 10 else
    if v < 1073741824 then 13 else 14

def final (base : Val) (s : Cpu) : Cpu := runP (program base) (fuel s) s

def ReferenceGuarantee : Prop := ∀ base s (h : Entry base s),
  let v := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
  let bound : v.toNat < 2 ^ 62 := by simpa [v] using h.2.2.2.2.2.2.2.2.2.2.2.2.1
  (final base s).mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (width v bound))

def FrameGuarantee : Prop := ∀ base s, Entry base s → ∀ a,
  (∀ i < 8, a ≠ s.regs.rsi + BitVec.ofNat 64 i) →
  (final base s).mem.read a = s.mem.read a

def CallGuarantee : Prop := ∀ base s, Entry base s →
  (final base s).regs = {s.regs with rax := 0, rdx := s.mem.readSize .q s.regs.rdi, rsp := s.regs.rsp + 8} ∧
  (final base s).rip = s.mem.readSize .q s.regs.rsp ∧ (final base s).ms = none

/-- Retired PCs are obtained from actual program-indexed execution. -/
def pcs (p : Program) : Nat → Cpu → List Val
  | 0, _ => []
  | n + 1, s => s.rip :: pcs p n (stepP p s)

def observations (base : Val) (s : Cpu) : List Val × List Val :=
  (pcs (program base) (fuel s) s, [s.regs.rdi, s.regs.rsi, s.regs.rsp])

def PublicEquivalent (b₁ b₂ : Val) (s₁ s₂ : Cpu) : Prop :=
  b₁ = b₂ ∧ s₁.regs.rdi = s₂.regs.rdi ∧ s₁.regs.rsi = s₂.regs.rsi ∧
  s₁.regs.rsp = s₂.regs.rsp ∧ fuel s₁ = fuel s₂

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  PublicEquivalent b₁ b₂ s₁ s₂ → observations b₁ s₁ = observations b₂ s₂

/-- No calls, allocations, external effects or pending work occur in this leaf.
    These generic clauses are witnessed by its exact frame and call result. -/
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
  memoryOrdering := CallGuarantee
  terminationAndBounds := CallGuarantee
  progressAssumptions := CallGuarantee
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := PublicTrace
  interactionReference := FrameGuarantee
  effectPaths := FrameGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vlen.X86_64
