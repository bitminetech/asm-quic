import Models.QuicRd24X86_64

namespace Quic.Rd24.X86_64

open X86

def input (s : Cpu) : Word := s.regs.rdi
def availablePtr (s : Cpu) : Word := s.regs.rsi
def output (s : Cpu) : Word := s.regs.rdx
def available (s : Cpu) : Word := s.mem.readSize .q (availablePtr s)

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  wire : AlignedExtent (input s) (available s).toNat
  count : AlignedExtent (availablePtr s) 8
  out : AlignedExtent (output s) 8
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (output s) 8 base bytes.length
  separateInput : Apart (output s) 8 (input s) (available s).toNat
  separateCount : Apart (output s) 8 (availablePtr s) 8
  separateRet : Apart (output s) 8 s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalWire : ∀ i, i < (available s).toNat → canonical (relativeAddress (input s) i) = true
  canonicalCount : ∀ i, i < 8 → canonical (relativeAddress (availablePtr s) i) = true
  canonicalOut : ∀ i, i < 8 → canonical (relativeAddress (output s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def referenceMemory (s : Cpu) : Mem :=
  writeReference (available s) s.mem.read (input s) s.mem (s.mem.writeSize .q (output s))

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) (n : Nat) : TraceEvent := (atSite off, some (a, n), none)
  [read 0 (availablePtr s) 8, pure 4] ++
  (if sufficient (available s) then
    [read 6 (input s) 1, pure 9, read 12 (input s + 1) 1, pure 16, pure 19,
     read 21 (input s + 2) 1, pure 25, (atSite 27, none, some (output s, 8)),
     pure 30, read 32 s.regs.rsp 8]
   else [pure 33, read 38 s.regs.rsp 8])

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := statusWord (available s), rcx := t.regs.rcx} ∧
  t.ms = none ∧ ambient t = ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
    NormalReturn s t ∧ (expectedTrace base s).length ≤ 12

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

end Quic.Rd24.X86_64
