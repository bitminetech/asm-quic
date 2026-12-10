import Models.QuicRd8ARM64

namespace Quic.Rd8.ARM64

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
  code : (Quic.Baseline.Region.mk base 36).Valid
  wire : AlignedExtent (input s) (available s).toNat
  count : AlignedExtent (availablePtr s) 8
  out : AlignedExtent (output s) 8
  separateCode : Apart (output s) 8 base 36
  separateInput : Apart (output s) 8 (input s) (available s).toNat
  separateCount : Apart (output s) 8 (availablePtr s) 8
  readCount : s.mem.canRead (availablePtr s) 8 = true
  readInput : sufficient (available s) → ∀ i, i < 1 →
    s.mem.canRead (relativeAddress (input s) i) 1 = true
  writeOutput : s.mem.canWrite (output s) 8 = true

def referenceMemory (s : State) : Memory :=
  writeReference (available s) s.mem.read8 (input s) s.mem (s.mem.write64 (output s))

def expectedTrace (base : Word) (s : State) : List Quic.Rd8.TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : Quic.Rd8.TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) (n : Nat) : Quic.Rd8.TraceEvent := (atSite off, some (a, n), none)
  [read 0 (availablePtr s) 8, pure 4, pure 8] ++
  (if sufficient (available s) then
    [read 12 (input s) 1, (atSite 16, none, some (output s, 8)), pure 20, pure 24]
   else [pure 28, pure 32])

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
  input t = statusWord (available s) ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 3 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 7

def equalRequirements : Quic.Baseline.Requirements where
  image := (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)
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
  confidentialityClassification := Contract
  publicControlAndAddresses := Contract
  callerConfidentialityObligations := Contract
  timingModel := Contract
  permittedDisclosure := Contract
  otherTimingClaims := Contract
  interactionReference := Contract
  effectPaths := Contract
  queuedOwnership := Contract
  integrationClaims := Contract

def Expected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Rd8.ARM64
