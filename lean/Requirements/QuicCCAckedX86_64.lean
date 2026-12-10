import Models.QuicCCAckedX86_64

namespace Quic.CCAcked.X86_64

open X86

def cc (s : Cpu) : Word := s.regs.rdi
def sentPtr (s : Cpu) : Word := s.regs.rsi
def sizePtr (s : Cpu) : Word := s.regs.rdx
def before (s : Cpu) : CongestionState := snapshot (s.mem.readSize .q) (cc s)
def sent (s : Cpu) : Word := s.mem.readSize .q (sentPtr s)
def ackedSize (s : Cpu) : Word := s.mem.readSize .q (sizePtr s)

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  state : AlignedExtent (cc s) stateSize
  send : AlignedExtent (sentPtr s) 8
  sizeReg : AlignedExtent (sizePtr s) 8
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (cc s) stateSize base bytes.length
  separateSent : Apart (cc s) stateSize (sentPtr s) 8
  separateSize : Apart (cc s) stateSize (sizePtr s) 8
  separateRet : Apart (cc s) stateSize s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalState : ∀ i, i < stateSize → canonical (relativeAddress (cc s) i) = true
  canonicalSent : ∀ i, i < 8 → canonical (relativeAddress (sentPtr s) i) = true
  canonicalSize : ∀ i, i < 8 → canonical (relativeAddress (sizePtr s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false


def referenceMemory (s : Cpu) : Mem :=
  let result := transition (before s) (sent s) (ackedSize s)
  if updatesWindow (before s) (sent s) (ackedSize s) then
    s.mem.writeSize .q (cc s + windowOffset) result.state.window
  else s.mem

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  let prior := before s
  let bytesAcked := ackedSize s
  let product := datagramSize * bytesAcked.toNat
  let ok := [pure 88, read 90 s.regs.rsp]
  let invalid := [pure 91, read 96 s.regs.rsp]
  let commit := [pure 80, pure 83] ++
    (if updatesWindow prior (sent s) bytesAcked then
      [write 85 (cc s + windowOffset)] ++ ok
    else invalid)
  [read 0 (sentPtr s), read 3 (cc s + recoveryOffset), pure 7] ++
  (if outsideRecovery prior (sent s) then
    [read 9 (sizePtr s), read 12 (cc s + windowOffset), read 15 (cc s + thresholdOffset), pure 19] ++
      (if avoidance prior then
        [pure 21, pure 24] ++
          (if prior.window = 0 then invalid
           else [pure 26, pure 31, pure 34] ++
             (if limit ≤ product then invalid
              else ([36, 41] ++
                divisionSites [43, 46, 49, 52, 55, 58] [60, 63, 66, 69] [73, 75] prior.window 64
                  (BitVec.ofNat 64 product) ++ [77]).map pure ++ commit))
       else commit)
   else ok)

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = (transition (before s) (sent s) (ackedSize s)).status ∧
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r9 →
    r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
  t.ms = none ∧ ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 800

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

end Quic.CCAcked.X86_64
