import Models.QuicRTTSampleARM64

namespace Quic.RTTSample.ARM64

open Arm64

def conn (s : State) : Word := s.readReg64 (.gpr 0)
def latestPtr (s : State) : Word := s.readReg64 (.gpr 1)
def delayPtr (s : State) : Word := s.readReg64 (.gpr 2)
def nowPtr (s : State) : Word := s.readReg64 (.gpr 3)
def before (s : State) : Estimator := snapshot s.mem.read64 (conn s)
def latest (s : State) : Word := s.mem.read64 (latestPtr s)
def delay (s : State) : Word := s.mem.read64 (delayPtr s)
def now (s : State) : Word := s.mem.read64 (nowPtr s)
def confirmedHandshake (s : State) : Bool := confirmed (s.mem.read64 (conn s + flagsOffset))
def cap (s : State) : Word := s.mem.read64 (conn s + delayOffset)

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 (.gpr 30)).toNat % 4 = 0
  code : (Quic.Baseline.Region.mk base (4 * words.length)).Valid
  state : AlignedExtent (conn s) connectionSize
  latestExtent : AlignedExtent (latestPtr s) 8
  delayExtent : AlignedExtent (delayPtr s) 8
  nowExtent : AlignedExtent (nowPtr s) 8
  separateCode : Apart (conn s) connectionSize base (4 * words.length)
  separateLatest : Apart (conn s) connectionSize (latestPtr s) 8
  separateDelay : Apart (conn s) connectionSize (delayPtr s) 8
  separateNow : Apart (conn s) connectionSize (nowPtr s) 8
  readLatest : s.mem.canRead (latestPtr s) 8 = true
  readDelay : s.mem.canRead (delayPtr s) 8 = true
  readNow : s.mem.canRead (nowPtr s) 8 = true
  readFirst : s.mem.canRead (conn s + firstOffset) 8 = true
  readMinimum : s.mem.canRead (conn s + minimumOffset) 8 = true
  readFlags : s.mem.canRead (conn s + flagsOffset) 8 = true
  readCap : s.mem.canRead (conn s + delayOffset) 8 = true
  readSmooth : s.mem.canRead (conn s + smoothedOffset) 8 = true
  readVar : s.mem.canRead (conn s + varianceOffset) 8 = true
  writeLatest : s.mem.canWrite (conn s + latestOffset) 8 = true
  writeFirst : s.mem.canWrite (conn s + firstOffset) 8 = true
  writeMinimum : s.mem.canWrite (conn s + minimumOffset) 8 = true
  writeSmooth : s.mem.canWrite (conn s + smoothedOffset) 8 = true
  writeVar : s.mem.canWrite (conn s + varianceOffset) 8 = true

def referenceMemory (s : State) : Memory :=
  let prior := before s
  let result := transition prior (confirmedHandshake s) (cap s) (latest s) (delay s) (now s)
  writeEstimate Memory.write64 s.mem (conn s) (decide (prior.first = unset)) result

def expectedTrace (base : Word) (s : State) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (relativeAddress base off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (relativeAddress base off, none, some (a, 8))
  let conn := conn s
  let prior := before s
  let sample := latest s
  let low := minWord sample prior.minimum
  let capped := cappedDelay (confirmedHandshake s) (delay s) (cap s)
  [read 0 (latestPtr s), write 4 (conn + latestOffset), read 8 (conn + firstOffset), pure 12, pure 16] ++
  (if prior.first = unset then
    [read 20 (nowPtr s), write 24 (conn + firstOffset), write 28 (conn + minimumOffset),
      write 32 (conn + smoothedOffset), pure 36, write 40 (conn + varianceOffset), pure 44]
  else
    [read 48 (conn + minimumOffset), pure 52, pure 56, write 60 (conn + minimumOffset),
      read 64 (delayPtr s), read 68 (conn + flagsOffset), pure 72, pure 76] ++
    (if confirmedHandshake s then [read 80 (conn + delayOffset), pure 84, pure 88] else []) ++
    [pure 92, pure 96, pure 100] ++
    (if (sample - low).toNat < capped.toNat then [] else [pure 104]) ++
    [read 108 (conn + smoothedOffset), pure 112, pure 116, read 120 (conn + varianceOffset)] ++
    [124, 128, 132, 136, 140, 144].map pure ++ [write 148 (conn + varianceOffset)] ++
    [152, 156, 160, 164, 168, 172].map pure ++ [write 176 (conn + smoothedOffset)]) ++
  [pure 180, pure 184]

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
  conn t = status ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 47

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

end Quic.RTTSample.ARM64
