import Models.QuicRTTSampleX86_64

namespace Quic.RTTSample.X86_64

open X86

def conn (s : Cpu) : Word := s.regs.rdi
def latestPtr (s : Cpu) : Word := s.regs.rsi
def delayPtr (s : Cpu) : Word := s.regs.rdx
def nowPtr (s : Cpu) : Word := s.regs.rcx
def before (s : Cpu) : Estimator := snapshot (s.mem.readSize .q) (conn s)
def latest (s : Cpu) : Word := (s.mem.readSize .q) (latestPtr s)
def delay (s : Cpu) : Word := (s.mem.readSize .q) (delayPtr s)
def now (s : Cpu) : Word := (s.mem.readSize .q) (nowPtr s)
def confirmedHandshake (s : Cpu) : Bool := confirmed ((s.mem.readSize .q) (conn s + flagsOffset))
def cap (s : Cpu) : Word := (s.mem.readSize .q) (conn s + delayOffset)

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  state : AlignedExtent (conn s) connectionSize
  latestExtent : AlignedExtent (latestPtr s) 8
  delayExtent : AlignedExtent (delayPtr s) 8
  nowExtent : AlignedExtent (nowPtr s) 8
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (conn s) connectionSize base bytes.length
  separateLatest : Apart (conn s) connectionSize (latestPtr s) 8
  separateDelay : Apart (conn s) connectionSize (delayPtr s) 8
  separateNow : Apart (conn s) connectionSize (nowPtr s) 8
  separateRet : Apart (conn s) connectionSize s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalState : ∀ i, i < connectionSize → canonical (relativeAddress (conn s) i) = true
  canonicalLatest : ∀ i, i < 8 → canonical (relativeAddress (latestPtr s) i) = true
  canonicalDelay : ∀ i, i < 8 → canonical (relativeAddress (delayPtr s) i) = true
  canonicalNow : ∀ i, i < 8 → canonical (relativeAddress (nowPtr s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false


def referenceMemory (s : Cpu) : Mem :=
  let prior := before s
  let result := transition prior (confirmedHandshake s) (cap s) (latest s) (delay s) (now s)
  writeEstimate (fun m a v => m.writeSize .q a v) s.mem (conn s) (decide (prior.first = unset)) result

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (relativeAddress base off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (relativeAddress base off, none, some (a, 8))
  let conn := conn s
  let prior := before s
  let sample := latest s
  let low := minWord sample prior.minimum
  let capped := cappedDelay (confirmedHandshake s) (delay s) (cap s)
  let adjusted := adjustedSample sample low capped
  [read 0 (latestPtr s), write 3 (conn + latestOffset), read 10 (conn + firstOffset), pure 18] ++
  (if prior.first = unset then
    [read 20 (nowPtr s), write 23 (conn + firstOffset), write 30 (conn + minimumOffset),
      write 37 (conn + smoothedOffset), pure 44, write 47 (conn + varianceOffset), pure 54]
  else
    [read 59 (conn + minimumOffset), pure 66, pure 69] ++
    (if sample.toNat < prior.minimum.toNat then [pure 71] else []) ++
    [write 74 (conn + minimumOffset), read 81 (delayPtr s), read 84 (conn + flagsOffset), pure 92] ++
    (if confirmedHandshake s then
      [read 94 (conn + delayOffset), pure 101, pure 104] ++
      (if (delay s).toNat < (cap s).toNat then [] else [pure 106])
    else []) ++
    [109, 112, 115, 118].map pure ++
    (if (sample - low).toNat < capped.toNat then [] else [pure 120]) ++
    [read 123 (conn + smoothedOffset), pure 130, pure 133, pure 136] ++
    (if prior.smoothed.toNat < adjusted.toNat then [pure 138] else []) ++
    [read 141 (conn + varianceOffset)] ++
    [148, 151, 155, 158, 161, 164, 168, 171, 174, 178, 181].map pure ++
    [write 185 (conn + varianceOffset)] ++
    [192, 195, 199, 202, 205, 208, 212, 215, 219, 222, 225].map pure ++
    [write 229 (conn + smoothedOffset)]) ++
  [pure 236, read 238 s.regs.rsp]

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = status ∧
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
    r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
  t.ms = none ∧ ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 56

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

end Quic.RTTSample.X86_64
