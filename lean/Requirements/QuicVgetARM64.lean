import Models.QuicVgetARM64
import Requirements.QuicVget

namespace Quic.Vget.ARM64

open Arm64

def input (s : State) : Word := s.readReg64 (.gpr 0)
def availablePtr (s : State) : Word := s.readReg64 (.gpr 1)
def output (s : State) : Word := s.readReg64 (.gpr 2)
def available (s : State) : Word := s.mem.read64 (availablePtr s)

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 (.gpr 30)).toNat % 4 = 0
  code : (Quic.Baseline.Region.mk base imageBytes.length).Valid
  wire : AlignedExtent (input s) (available s).toNat
  count : AlignedExtent (availablePtr s) 8
  out : AlignedExtent (output s) 16
  separateCode : Apart (output s) 16 base imageBytes.length
  separateInput : Apart (output s) 16 (input s) (available s).toNat
  separateCount : Apart (output s) 16 (availablePtr s) 8
  readCount : s.mem.canRead (availablePtr s) 8 = true
  readInput : ∀ i, i < min (available s).toNat 8 →
    s.mem.canRead (relativeAddress (input s) i) 1 = true
  writeOutput : s.mem.canWrite (output s) 8 = true
  writeValue : s.mem.canWrite (relativeAddress (output s) 8) 8 = true

def selectedWidth (s : State) : Nat := width (available s) s.mem.read8 (input s)

def referenceMemory (s : State) : Memory :=
  writeReference (available s) s.mem.read8 (input s) s.mem fun w v =>
    (s.mem.write64 (output s) w).write64 (relativeAddress (output s) 8) v

def expectedTrace (base : Word) (s : State) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
  path base (input s) (availablePtr s) (output s) (available s) (selectedWidth s)
    0 [4] 8 [12, 16, 20, 24, 28] [pure 80, pure 84]
    32 [36, 40] ([44, 48], []) 52 [56, 60, 64] 68 [pure 72, pure 76]

def observeStep (s : State) (i : Instr) : TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ size _ _ addr => some ((evalAddrMode s addr).1, size.bytes)
    | _ => none,
    match i with
    | .str size _ addr => some ((evalAddrMode s addr).1, size.bytes)
    | _ => none)

inductive Fetched (prog : Program) : State → List TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List TraceEvent}
      (running : s.status = .Running)
      (instruction : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observeStep s i :: trace) u

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero}

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ ambient t = ambient s ∧
  t.readReg64 (.gpr 0) = statusWord (available s) s.mem.read8 (input s) ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def expectedSteps : Nat := 58

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
    NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  b₁ = b₂ → input s₁ = input s₂ → availablePtr s₁ = availablePtr s₂ →
  output s₁ = output s₂ → s₁.readReg64 (.gpr 30) = s₂.readReg64 (.gpr 30) →
  available s₁ = available s₂ → selectedWidth s₁ = selectedWidth s₂ →
  expectedTrace b₁ s₁ = expectedTrace b₂ s₂

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes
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

end Quic.Vget.ARM64
