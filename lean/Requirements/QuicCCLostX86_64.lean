import Models.QuicCCLostX86_64

namespace Quic.CCLost.X86_64

open X86

def conn (s : Cpu) : Word := s.regs.rdi
def sentPtr (s : Cpu) : Word := s.regs.rsi
def nowPtr (s : Cpu) : Word := s.regs.rdx
def before (s : Cpu) : CongestionState := snapshot (s.mem.readSize .q) (conn s)
def sent (s : Cpu) : Word := s.mem.readSize .q (sentPtr s)
def now (s : Cpu) : Word := s.mem.readSize .q (nowPtr s)

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  state : AlignedExtent (conn s) connectionSize
  send : AlignedExtent (sentPtr s) 8
  clock : AlignedExtent (nowPtr s) 8
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (conn s) connectionSize base bytes.length
  separateSent : Apart (conn s) connectionSize (sentPtr s) 8
  separateNow : Apart (conn s) connectionSize (nowPtr s) 8
  separateRet : Apart (conn s) connectionSize s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalState : ∀ i, i < connectionSize → canonical (relativeAddress (conn s) i) = true
  canonicalSent : ∀ i, i < 8 → canonical (relativeAddress (sentPtr s) i) = true
  canonicalNow : ∀ i, i < 8 → canonical (relativeAddress (nowPtr s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def referenceMemory (s : Cpu) : Mem :=
  let old := before s
  if newEpoch old (sent s) then
    let result := transition old (sent s) (now s)
    let m := s.mem.writeSize .q (conn s + recoveryOffset) result.recovery
    let m := m.writeSize .q (conn s + thresholdOffset) result.threshold
    m.writeSize .q (conn s + windowOffset) result.window
  else s.mem

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  [read 0 (sentPtr s), read 3 (conn s + recoveryOffset), pure 10] ++
  (if newEpoch (before s) (sent s) then
    [read 12 (nowPtr s), write 15 (conn s + recoveryOffset), read 22 (conn s + windowOffset),
     pure 29, write 32 (conn s + thresholdOffset), pure 39, pure 45] ++
    (if (before s).window.toNat / 2 < minimumWindow then [pure 47] else []) ++
    [write 52 (conn s + windowOffset)]
   else []) ++ [pure 59, read 61 s.regs.rsp]

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := status} ∧
  t.ms = none ∧ ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
    NormalReturn s t ∧ (expectedTrace base s).length ≤ 14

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

end Quic.CCLost.X86_64
