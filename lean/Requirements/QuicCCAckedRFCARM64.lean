import Reference.QuicCCAckedRFC
import Requirements.QuicCCAckedARM64

namespace Quic.CCAckedRFC.ARM64

open Arm64 Quic.CCAcked

def gate : List (BitVec 32) := [0xf9400063, 0xb4000063, 0xd2800000, 0xd65f03c0]
def words := gate ++ CCAcked.ARM64.words
def program (base : Word) : Program := Program.ofWords base words

def underusedPtr (s : State) : Word := s.readReg64 (.gpr 3)
def underused (s : State) : Word := s.mem.read64 (underusedPtr s)
def bodyBase (base : Word) : Word := relativeAddress base 16

structure Entry (base : Word) (s : State) : Prop where
  pc : s.pc = base
  gateImage : ∀ i : Fin gate.length,
    let a := relativeAddress base (4 * i.val)
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true ∧ s.mem.read32 a = gate[i.val]
  code : (Quic.Baseline.Region.mk base (4 * words.length)).Valid
  separateGate : Apart (CCAcked.ARM64.cc s) stateSize base 16
  flag : AlignedExtent (underusedPtr s) 8
  separateFlag : Apart (CCAcked.ARM64.cc s) stateSize (underusedPtr s) 8
  readFlag : s.mem.canRead (underusedPtr s) 8 = true
  body : CCAcked.ARM64.Entry (bodyBase base) (s.setPC (bodyBase base))

def referenceMemory (s : State) : Memory :=
  if underused s = 0#64 then CCAcked.ARM64.referenceMemory s else s.mem

def expectedTrace (base : Word) (s : State) : List CCAcked.TraceEvent :=
  [(base, some (underusedPtr s, 8), none), (relativeAddress base 4, none, none)] ++
    (if underused s = 0#64 then CCAcked.ARM64.expectedTrace (bodyBase base) s
     else [(relativeAddress base 8, none, none), (relativeAddress base 12, none, none)])

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
  CCAcked.ARM64.cc t = (transition (CCAcked.ARM64.before s) (CCAcked.ARM64.sent s) (CCAcked.ARM64.ackedSize s) (underused s)).status ∧
  (∀ r : BitVec 5, 7 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
  CCAcked.ARM64.ambient t = CCAcked.ARM64.ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, CCAcked.ARM64.Fetched (program base) s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 642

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

end Quic.CCAckedRFC.ARM64
