import Models.QuicCCAckedARM64

namespace Quic.CCAcked.ARM64

open Arm64

def cc (s : State) : Word := s.readReg64 (.gpr 0)
def sentPtr (s : State) : Word := s.readReg64 (.gpr 1)
def sizePtr (s : State) : Word := s.readReg64 (.gpr 2)
def before (s : State) : CongestionState := snapshot s.mem.read64 (cc s)
def sent (s : State) : Word := s.mem.read64 (sentPtr s)
def ackedSize (s : State) : Word := s.mem.read64 (sizePtr s)

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 (.gpr 30)).toNat % 4 = 0
  code : (Quic.Baseline.Region.mk base (4 * words.length)).Valid
  state : AlignedExtent (cc s) stateSize
  send : AlignedExtent (sentPtr s) 8
  sizeReg : AlignedExtent (sizePtr s) 8
  separateCode : Apart (cc s) stateSize base (4 * words.length)
  separateSent : Apart (cc s) stateSize (sentPtr s) 8
  separateSize : Apart (cc s) stateSize (sizePtr s) 8
  readSent : s.mem.canRead (sentPtr s) 8 = true
  readSize : s.mem.canRead (sizePtr s) 8 = true
  readRecovery : s.mem.canRead (cc s + recoveryOffset) 8 = true
  readWindow : s.mem.canRead (cc s + windowOffset) 8 = true
  readThreshold : s.mem.canRead (cc s + thresholdOffset) 8 = true
  writeWindow : s.mem.canWrite (cc s + windowOffset) 8 = true


def referenceMemory (s : State) : Memory :=
  let result := transition (before s) (sent s) (ackedSize s)
  if updatesWindow (before s) (sent s) (ackedSize s) then
    s.mem.write64 (cc s + windowOffset) result.state.window
  else s.mem

def expectedTrace (base : Word) (s : State) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  let prior := before s
  let bytesAcked := ackedSize s
  let product := datagramSize * bytesAcked.toNat
  let ok := [pure 116, pure 120]
  let invalid := [pure 124, pure 128]
  let commit := [pure 104, pure 108] ++
    (if updatesWindow prior (sent s) bytesAcked then
      [write 112 (cc s + windowOffset)] ++ ok
    else invalid)
  [read 0 (sentPtr s), read 4 (cc s + recoveryOffset), pure 8, pure 12] ++
  (if outsideRecovery prior (sent s) then
    [read 16 (sizePtr s), read 20 (cc s + windowOffset), read 24 (cc s + thresholdOffset), pure 28, pure 32] ++
      (if avoidance prior then
        [pure 36] ++
          (if prior.window = 0 then invalid
           else [pure 40, pure 44, pure 48] ++
             (if limit ≤ product then invalid
              else ([52, 56, 60] ++
                divisionSites [64, 68, 72, 76, 80] [84, 88, 92] [96] prior.window 64
                  (BitVec.ofNat 64 product) ++ [100]).map pure ++ commit))
       else commit)
   else ok)

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
  cc t = (transition (before s) (sent s) (ackedSize s)).status ∧
  (∀ r : BitVec 5, 7 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 640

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

end Quic.CCAcked.ARM64
