import Proofs.Baseline
import Models.QuicNonceARM64
import Reference.QuicNonce

namespace Quic.Nonce.ARM64
open Arm64
open Quic.Vlen.ARM64 (Observation run)

structure Entry (base : BitVec 64) (s : State) : Prop where
  running : s.status = .Running
  image : HasImage base s.mem
  pc : s.pc = base
  entryAligned : base.toNat % 4 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackAligned : s.sp.toNat % 16 = 0
  keysAligned : (s.readReg64 .x0).toNat % 8 = 0
  numberAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  keysExtent : (Quic.Baseline.Region.mk (s.readReg64 .x0) 48).Valid
  numberExtent : (Quic.Baseline.Region.mk (s.readReg64 .x1) 8).Valid
  outputExtent : (Quic.Baseline.Region.mk (s.readReg64 .x2) 16).Valid
  codeExtent : (Quic.Baseline.Region.mk base 48).Valid
  readKeysLow : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  readKeysHigh : s.mem.canRead (s.readReg64 .x0 + 24) 4 = true
  readNumber : s.mem.canRead (s.readReg64 .x1) 8 = true
  writeLow : s.mem.canWrite (s.readReg64 .x2) 8 = true
  writeHigh : s.mem.canWrite (s.readReg64 .x2 + 8) 4 = true
  writePadding : s.mem.canWrite (s.readReg64 .x2 + 12) 4 = true
  outputKeys : ∀ i j, i < 48 → j < 16 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 j
  outputNumber : ∀ i j, i < 8 → j < 16 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 48 → j < 16 →
    base + BitVec.ofNat 64 i ≠ s.readReg64 .x2 + BitVec.ofNat 64 j

def iv (s : State) : Vector UInt8 12 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 (16 + i.val)))

def number (s : State) : UInt64 := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1))

def expectedTrace (base : BitVec 64) (s : State) : List Observation :=
  let keys := s.readReg64 .x0
  let pn := s.readReg64 .x1
  let output := s.readReg64 .x2
  [.fetch base, .read (keys + 16) 8,
   .fetch (base + 4), .read (keys + 24) 4,
   .fetch (base + 8), .read pn 8,
   .fetch (base + 12), .fetch (base + 16), .fetch (base + 20), .fetch (base + 24),
   .fetch (base + 28), .write output 8,
   .fetch (base + 32), .write (output + 8) 4,
   .fetch (base + 36), .write (output + 12) 4,
   .fetch (base + 40), .fetch (base + 44), .returnTo (s.readReg64 .lr)]

def Output (s t : State) : Prop :=
  ∀ i : Fin 16, t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
    (outputByte (iv s) (number s) i).toBitVec

def Frame (s t : State) : Prop :=
  (∀ a, (∀ i, i < 16 → a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a) ∧ (∀ a, t.mem.perm a = s.mem.perm a)

def ABI (s t : State) : Prop :=
  t.readReg64 .x0 = 0 ∧ t.sp = s.sp ∧ t.pc = s.readReg64 .lr ∧ t.status = .Running ∧
  t.pstate = s.pstate ∧ (∀ index : Fin 31, 19 ≤ index.val → t.regs.read (BitVec.ofNat 5 index.val) = s.regs.read (BitVec.ofNat 5 index.val)) ∧
  t.vregs = s.vregs

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, run (program base) 12 s = some (t, expectedTrace base s) ∧
    Output s t ∧ Frame s t ∧ ABI s t

def PriorIndependent : Prop := ∀ bs bt s t s' t' a b, Entry bs s → Entry bt t →
  run (program bs) 12 s = some (s', a) → run (program bt) 12 t = some (t', b) →
  iv s = iv t → number s = number t → ∀ i : Fin 16,
    s'.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      t'.mem.read8 (t.readReg64 .x2 + BitVec.ofNat 64 i.val)

def PublicTrace : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
  ((run (program base) 12 s).map Prod.snd) = ((run (program base) 12 t).map Prod.snd)

def requirements : Quic.Baseline.Requirements where
  image := imageBytes
  referenceStatus := Contract
  sufficientCapacity := Contract
  referenceOutput := Contract
  priorContentsIndependent := PriorIndependent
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
  timingModel := Contract
  permittedDisclosure := Contract
  otherTimingClaims := Contract
  interactionReference := Contract
  effectPaths := Contract
  queuedOwnership := Contract
  integrationClaims := Contract

def EqualExpected : Prop := Quic.Baseline.Equal requirements
end Quic.Nonce.ARM64
