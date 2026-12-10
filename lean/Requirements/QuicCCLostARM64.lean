import Models.QuicCCLostARM64

namespace Quic.CCLost.ARM64

open Arm64

def conn (s : State) : Word := s.readReg64 (.gpr 0)
def sentPtr (s : State) : Word := s.readReg64 (.gpr 1)
def nowPtr (s : State) : Word := s.readReg64 (.gpr 2)
def before (s : State) : CongestionState := snapshot s.mem.read64 (conn s)
def sent (s : State) : Word := s.mem.read64 (sentPtr s)
def now (s : State) : Word := s.mem.read64 (nowPtr s)

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 (.gpr 30)).toNat % 4 = 0
  code : (Quic.Baseline.Region.mk base 64).Valid
  state : AlignedExtent (conn s) connectionSize
  send : AlignedExtent (sentPtr s) 8
  clock : AlignedExtent (nowPtr s) 8
  separateCode : Apart (conn s) connectionSize base 64
  separateSent : Apart (conn s) connectionSize (sentPtr s) 8
  separateNow : Apart (conn s) connectionSize (nowPtr s) 8
  readSent : s.mem.canRead (sentPtr s) 8 = true
  readNow : s.mem.canRead (nowPtr s) 8 = true
  readRecovery : s.mem.canRead (conn s + recoveryOffset) 8 = true
  readWindow : s.mem.canRead (conn s + windowOffset) 8 = true
  writeRecovery : s.mem.canWrite (conn s + recoveryOffset) 8 = true
  writeThreshold : s.mem.canWrite (conn s + thresholdOffset) 8 = true
  writeWindow : s.mem.canWrite (conn s + windowOffset) 8 = true

def referenceMemory (s : State) : Memory :=
  let old := before s
  if newEpoch old (sent s) then
    let result := transition old (sent s) (now s)
    let m := s.mem.write64 (conn s + recoveryOffset) result.recovery
    let m := m.write64 (conn s + thresholdOffset) result.threshold
    m.write64 (conn s + windowOffset) result.window
  else s.mem

def expectedTrace (base : Word) (s : State) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  [read 0 (sentPtr s), read 4 (conn s + recoveryOffset), pure 8, pure 12] ++
  (if newEpoch (before s) (sent s) then
    [read 16 (nowPtr s), write 20 (conn s + recoveryOffset),
     read 24 (conn s + windowOffset), pure 28, write 32 (conn s + thresholdOffset),
     pure 36, pure 40, pure 44] ++
    (if (before s).window.toNat / 2 < minimumWindow then [pure 48] else []) ++
    [write 52 (conn s + windowOffset)]
   else []) ++ [pure 56, pure 60]

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
  conn t = status ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 3 → r ≠ 4 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 16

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

end Quic.CCLost.ARM64
