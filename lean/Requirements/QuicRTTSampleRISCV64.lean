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

/-- Compare the bytes of one physical load with the invocation snapshot. -/
def WordUnchanged (entry s : RAMMachine) (physical : Address) : Prop :=
  ∀ i, i < 8 → s.mem[(physical + BitVec.ofNat 64 i).toNat]? =
    entry.mem[(physical + BitVec.ofNat 64 i).toNat]?

/-- The platform connects one virtual load to its physical backing and the
entry snapshot while that word's bytes are preserved. -/
structure LoadGrant (mapping : LinuxMapping) (s : RAMMachine) (address physical : Address) : Prop where
  unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
    .ok (.Virtaddr address) s
  translated : (translateAddr (.Virtaddr address) (.Load .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  data : (mem_read (.Load .Data) .PBMT_PMA (.Physaddr physical) 8 false false false).run s =
    .ok (.Ok (mappedBytes mapping address 8)) s

def ReadOnlyAddress (p : Call) (a : Address) : Prop :=
  a = p.latestPtr ∨ a = p.delayPtr ∨ a = p.nowPtr ∨
  a = p.conn + flagsOffset ∨ a = p.conn + delayOffset

def ReadAddress (p : Call) (a : Address) : Prop :=
  ReadOnlyAddress p a ∨ a = p.conn + firstOffset ∨ a = p.conn + minimumOffset ∨
    a = p.conn + smoothedOffset ∨ a = p.conn + varianceOffset

def WriteOffset (off : Address) : Prop :=
  off = latestOffset ∨ off = firstOffset ∨ off = minimumOffset ∨
    off = smoothedOffset ∨ off = varianceOffset

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  physical : Address → Address
  physicalRead : Address → Address
  firstBacking : physicalRead (p.conn + firstOffset) = physical firstOffset
  minimumBacking : physicalRead (p.conn + minimumOffset) = physical minimumOffset
  smoothedBacking : physicalRead (p.conn + smoothedOffset) = physical smoothedOffset
  varianceBacking : physicalRead (p.conn + varianceOffset) = physical varianceOffset
  protectReadOnly : ∀ a, ReadOnlyAddress p a →
    ∀ i, i < 8 → footprint (physicalRead a + BitVec.ofNat 64 i).toNat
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
  mode : ∀ s, ControlsAgree p.entry s → ∃ m, (translationMode .User).run s = .ok m s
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
  fetch : ∀ s, ProtectedFrame footprint p.entry s → ∀ i ∈ offsets,
    InitialFetchGranules map s (relativeAddress p.base i) (halfword i) (highHalf map p.base i)
  load : ∀ s, ProtectedFrame footprint p.entry s → ∀ a, ReadAddress p a →
    WordUnchanged p.entry s (physicalRead a) → LoadGrant map s a (physicalRead a)
  store : ∀ s, ProtectedFrame footprint p.entry s → ∀ off, WriteOffset off →
    OrdinaryWordWrite s (p.conn + off) (physical off)
  physicalSeparate : ∀ off, WriteOffset off →
    ∀ i, i < 8 → ¬ footprint (physical off + BitVec.ofNat 64 i).toNat
  distinctWords : ∀ a b, WriteOffset a → WriteOffset b →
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
    [read 96 (conn + smoothedOffset), pure 98, pure 102] ++
    (if prior.smoothed.toNat < adjusted.toNat then [pure 106] else []) ++
    [read 110 (conn + varianceOffset)] ++
    [114, 118, 122, 126, 128, 132, 136, 140].map pure ++ [write 144 (conn + varianceOffset)] ++
    [148, 152, 156, 160, 162, 164, 166, 170].map pure ++ [write 174 (conn + smoothedOffset)]) ++
  [pure 178, pure 180]

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 10 => pure (pc, none, some (← s.regs.get? .x14, 8))
  | 12 => pure (pc, some ((← s.regs.get? .x14) + 32, 8), none)
  | 22 => pure (pc, some (← s.regs.get? .x13, 8), none)
  | 26 => pure (pc, none, some ((← s.regs.get? .x14) + 32, 8))
  | 30 | 54 => pure (pc, none, some ((← s.regs.get? .x14) + 8, 8))
  | 32 | 174 => pure (pc, none, some ((← s.regs.get? .x14) + 16, 8))
  | 38 | 144 => pure (pc, none, some ((← s.regs.get? .x14) + 24, 8))
  | 44 => pure (pc, some ((← s.regs.get? .x14) + 8, 8), none)
  | 58 => pure (pc, some (← s.regs.get? .x12, 8), none)
  | 60 => pure (pc, some ((← s.regs.get? .x10) + 72, 8), none)
  | 76 => pure (pc, some ((← s.regs.get? .x13) + 49, 8), none)
  | 96 => pure (pc, some ((← s.regs.get? .x14) + 16, 8), none)
  | 110 => pure (pc, some ((← s.regs.get? .x14) + 24, 8), none)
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
    reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → t.regs.get? reg = c.p.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 55

/-- A sample with a different raw byte changes the latest RTT word on return. -/
def LatestMutation : Prop :=
  ∀ (c : Context) (i : Nat), i < 8 →
    c.p.entry.mem[(c.physical latestOffset + BitVec.ofNat 64 i).toNat]? ≠
      some (((latest c) >>> (8 * i)).setWidth 8) →
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ NormalReturn c t ∧
      ¬ WordUnchanged c.p.entry t (c.physical latestOffset)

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
