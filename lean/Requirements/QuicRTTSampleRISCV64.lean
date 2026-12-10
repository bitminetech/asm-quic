import Models.QuicRTTSampleRISCV64

noncomputable section
namespace Quic.RTTSample.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  entry : RAMMachine
  base : Address
  conn : Address
  latestPtr : Address
  delayPtr : Address
  nowPtr : Address
  stack : Address
  target : Address

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM map footprint scope
  wordPlatform : StableWordRAM footprint
  physical : Address → Address
  pc : p.entry.regs.get? .PC = some p.base
  conn : p.entry.regs.get? .x10 = some p.conn
  latest : p.entry.regs.get? .x11 = some p.latestPtr
  delay : p.entry.regs.get? .x12 = some p.delayPtr
  clock : p.entry.regs.get? .x13 = some p.nowPtr
  sp : p.entry.regs.get? .x2 = some p.stack
  ra : p.entry.regs.get? .x1 = some p.target
  stack : p.stack.toNat % 16 = 0
  target : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ m : Address, p.entry.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  stateExtent : AlignedExtent p.conn connectionSize
  latestExtent : AlignedExtent p.latestPtr 8
  delayExtent : AlignedExtent p.delayPtr 8
  nowExtent : AlignedExtent p.nowPtr 8
  codeExtent : (Quic.Baseline.Region.mk p.base bytes.length).Valid
  separateCode : Apart p.conn connectionSize p.base bytes.length
  separateLatest : Apart p.conn connectionSize p.latestPtr 8
  separateDelay : Apart p.conn connectionSize p.delayPtr 8
  separateNow : Apart p.conn connectionSize p.nowPtr 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  codeScope : ∀ i ∈ offsets,
    scope (relativeAddress p.base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ offsets, InitialFetchGranules map p.entry (relativeAddress p.base i)
    (halfword i) (highHalf map p.base i)
  readScope : ∀ a, a = p.latestPtr ∨ a = p.delayPtr ∨ a = p.nowPtr ∨ a = p.conn + firstOffset ∨
    a = p.conn + minimumOffset ∨ a = p.conn + flagsOffset ∨ a = p.conn + delayOffset ∨
    a = p.conn + smoothedOffset ∨ a = p.conn + varianceOffset →
    scope a 8 (.Load .Data)
  readable : ∀ a, a = p.latestPtr ∨ a = p.delayPtr ∨ a = p.nowPtr ∨ a = p.conn + firstOffset ∨
    a = p.conn + minimumOffset ∨ a = p.conn + flagsOffset ∨ a = p.conn + delayOffset ∨
    a = p.conn + smoothedOffset ∨ a = p.conn + varianceOffset →
    OrdinaryRead map p.entry a 8 (.Load .Data)
  unmasked : ∀ a, a = p.latestPtr ∨ a = p.delayPtr ∨ a = p.nowPtr ∨ a = p.conn + firstOffset ∨
    a = p.conn + minimumOffset ∨ a = p.conn + flagsOffset ∨ a = p.conn + delayOffset ∨
    a = p.conn + smoothedOffset ∨ a = p.conn + varianceOffset →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run p.entry = .ok (.Virtaddr a) p.entry
  writable : ∀ off, off = latestOffset ∨ off = firstOffset ∨ off = minimumOffset ∨ off = smoothedOffset ∨ off = varianceOffset →
    OrdinaryWordWrite p.entry (p.conn + off) (physical off)
  physicalSeparate : ∀ off, off = latestOffset ∨ off = firstOffset ∨ off = minimumOffset ∨ off = smoothedOffset ∨ off = varianceOffset →
    ∀ i, i < 8 → ¬ footprint (physical off + BitVec.ofNat 64 i).toNat
  distinctWords : ∀ a b,
    (a = latestOffset ∨ a = firstOffset ∨ a = minimumOffset ∨ a = smoothedOffset ∨ a = varianceOffset) →
    (b = latestOffset ∨ b = firstOffset ∨ b = minimumOffset ∨ b = smoothedOffset ∨ b = varianceOffset) →
    a ≠ b → Apart (physical a) 8 (physical b) 8

def before (c : Context) : Estimator := snapshot (fun a => mappedBytes c.map a 8) c.p.conn
def latest (c : Context) : Word := mappedBytes c.map c.p.latestPtr 8
def delay (c : Context) : Word := mappedBytes c.map c.p.delayPtr 8
def now (c : Context) : Word := mappedBytes c.map c.p.nowPtr 8
def confirmedHandshake (c : Context) : Bool := confirmed (mappedBytes c.map (c.p.conn + flagsOffset) 8)
def cap (c : Context) : Word := mappedBytes c.map (c.p.conn + delayOffset) 8

def referenceMemory (c : Context) :=
  let prior := before c
  let result := transition prior (confirmedHandshake c) (cap c) (latest c) (delay c) (now c)
  (writeEstimate (fun m a v => patchWord m (c.physical (a - c.p.conn)) v)
    c.p.entry c.p.conn (decide (prior.first = unset)) result).mem

def expectedTrace (c : Context) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress c.p.base off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (relativeAddress c.p.base off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (relativeAddress c.p.base off, none, some (a, 8))
  let conn := c.p.conn
  let prior := before c
  let sample := latest c
  let low := minWord sample prior.minimum
  let capped := cappedDelay (confirmedHandshake c) (delay c) (cap c)
  let adjusted := adjustedSample sample low capped
  [read 0 c.p.latestPtr, pure 2, pure 4, pure 8, write 10 (conn + latestOffset),
    read 12 (conn + firstOffset), pure 16, pure 18] ++
  (if prior.first = unset then
    [read 22 c.p.nowPtr, write 26 (conn + firstOffset), write 30 (conn + minimumOffset),
      write 32 (conn + smoothedOffset), pure 34, write 38 (conn + varianceOffset), pure 42]
  else
    [read 44 (conn + minimumOffset), pure 48] ++
    (if sample.toNat < prior.minimum.toNat then [pure 52] else []) ++
    [write 54 (conn + minimumOffset), read 58 c.p.delayPtr, read 60 (conn + flagsOffset),
      pure 64, pure 68] ++
    (if confirmedHandshake c then
      [pure 72, read 76 (conn + delayOffset), pure 80] ++
      (if (delay c).toNat < (cap c).toNat then [] else [pure 84])
    else []) ++
    [pure 86, pure 90] ++
    (if (sample - low).toNat < capped.toNat then [] else [pure 94]) ++
    [read 96 (conn + smoothedOffset), pure 100, pure 104] ++
    (if prior.smoothed.toNat < adjusted.toNat then [pure 108] else []) ++
    [read 112 (conn + varianceOffset)] ++
    [116, 120, 124, 128, 130, 134, 138, 142].map pure ++ [write 146 (conn + varianceOffset)] ++
    [150, 154, 158, 162, 164, 168, 170, 174].map pure ++ [write 178 (conn + smoothedOffset)]) ++
  [pure 182, pure 184]

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 10 => pure (pc, none, some (← s.regs.get? .x14, 8))
  | 12 => pure (pc, some ((← s.regs.get? .x14) + 32, 8), none)
  | 22 => pure (pc, some (← s.regs.get? .x13, 8), none)
  | 26 => pure (pc, none, some ((← s.regs.get? .x14) + 32, 8))
  | 30 | 54 => pure (pc, none, some ((← s.regs.get? .x14) + 8, 8))
  | 32 | 178 => pure (pc, none, some ((← s.regs.get? .x14) + 16, 8))
  | 38 | 146 => pure (pc, none, some ((← s.regs.get? .x14) + 24, 8))
  | 44 => pure (pc, some ((← s.regs.get? .x14) + 8, 8), none)
  | 58 => pure (pc, some (← s.regs.get? .x12, 8), none)
  | 60 => pure (pc, some ((← s.regs.get? .x10) + 72, 8), none)
  | 76 => pure (pc, some ((← s.regs.get? .x31) + 49, 8), none)
  | 96 => pure (pc, some ((← s.regs.get? .x14) + 16, 8), none)
  | 112 => pure (pc, some ((← s.regs.get? .x14) + 24, 8), none)
  | _ => pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some status ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x5 → reg ≠ .x6 →
    reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → t.regs.get? reg = c.p.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 55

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

end Quic.RTTSample.RISCV64
