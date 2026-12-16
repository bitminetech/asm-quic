import Models.RISCV64Resident
import Models.QuicCCLostRISCV64

noncomputable section
namespace Quic.CCLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  entry : RAMMachine
  base : Address
  conn : Address
  sentPtr : Address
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

def ReadAddress (p : Call) (a : Address) : Prop :=
  a = p.sentPtr ∨ a = p.nowPtr ∨ a = p.conn + recoveryOffset ∨ a = p.conn + windowOffset

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  physical : Address → Address
  physicalRead : Address → Address
  recoveryBacking : physicalRead (p.conn + recoveryOffset) = physical recoveryOffset
  windowBacking : physicalRead (p.conn + windowOffset) = physical windowOffset
  pc : p.entry.regs.get? .PC = some p.base
  conn : p.entry.regs.get? .x10 = some p.conn
  sent : p.entry.regs.get? .x11 = some p.sentPtr
  clock : p.entry.regs.get? .x12 = some p.nowPtr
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
  sentExtent : AlignedExtent p.sentPtr 8
  nowExtent : AlignedExtent p.nowPtr 8
  codeExtent : (Quic.Baseline.Region.mk p.base bytes.length).Valid
  separateCode : Apart p.conn connectionSize p.base bytes.length
  separateSent : Apart p.conn connectionSize p.sentPtr 8
  separateNow : Apart p.conn connectionSize p.nowPtr 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  fetch : ∀ s, ResidentFrame footprint p.entry s → ∀ i ∈ offsets,
    InitialFetchGranules map s (relativeAddress p.base i) (halfword i) (highHalf map p.base i)
  load : ∀ s, ResidentFrame footprint p.entry s → ∀ a, ReadAddress p a →
    WordUnchanged p.entry s (physicalRead a) → LoadGrant map s a (physicalRead a)
  store : ∀ s, ResidentFrame footprint p.entry s → ∀ off,
    off = recoveryOffset ∨ off = windowOffset ∨ off = thresholdOffset →
    OrdinaryWordWrite s (p.conn + off) (physical off)
  physicalSeparate : ∀ off, off = recoveryOffset ∨ off = windowOffset ∨ off = thresholdOffset →
    ∀ i, i < 8 → ¬ footprint (physical off + BitVec.ofNat 64 i).toNat
  distinctWords : ∀ a b,
    (a = recoveryOffset ∨ a = windowOffset ∨ a = thresholdOffset) →
    (b = recoveryOffset ∨ b = windowOffset ∨ b = thresholdOffset) →
    a ≠ b → Apart (physical a) 8 (physical b) 8

def before (c : Context) : CongestionState := snapshot (fun a => mappedBytes c.map a 8) c.p.conn
def sentWord (c : Context) : Word := mappedBytes c.map c.p.sentPtr 8
def nowWord (c : Context) : Word := mappedBytes c.map c.p.nowPtr 8

def referenceMemory (c : Context) :=
  let old := before c
  if newEpoch old (sentWord c) then
    let result := transition old (sentWord c) (nowWord c)
    let m := patchWord c.p.entry (c.physical recoveryOffset) result.recovery
    let m := patchWord m (c.physical thresholdOffset) result.threshold
    (patchWord m (c.physical windowOffset) result.window).mem
  else c.p.entry.mem

def expectedTrace (c : Context) : List TraceEvent :=
  let atSite := relativeAddress c.p.base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  [pure 0, read 4 c.p.sentPtr, read 6 (c.p.conn + recoveryOffset), pure 10] ++
  (if newEpoch (before c) (sentWord c) then
    [read 14 c.p.nowPtr, write 16 (c.p.conn + recoveryOffset), read 20 (c.p.conn + windowOffset),
     pure 24, write 26 (c.p.conn + thresholdOffset), pure 30, pure 32, pure 36] ++
    (if (before c).window.toNat / 2 < minimumWindow then [pure 40] else []) ++
    [write 42 (c.p.conn + windowOffset)]
  else []) ++ [pure 46, pure 48]

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 4 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 6 => pure (pc, some ((← s.regs.get? .x15) + 201, 8), none)
  | 14 => pure (pc, some (← s.regs.get? .x12, 8), none)
  | 16 => pure (pc, none, some ((← s.regs.get? .x15) + 201, 8))
  | 20 => pure (pc, some ((← s.regs.get? .x15) + 185, 8), none)
  | 26 => pure (pc, none, some ((← s.regs.get? .x15) + 193, 8))
  | 42 => pure (pc, none, some ((← s.regs.get? .x15) + 185, 8))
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
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → t.regs.get? reg = c.p.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 16

/-- A new epoch whose recovery byte differs from the entry snapshot retires
to the caller with a changed recovery word. -/
def RecoveryMutation : Prop :=
  ∀ (c : Context) (i : Nat), i < 8 → newEpoch (before c) (sentWord c) →
    c.p.entry.mem[(c.physical recoveryOffset + BitVec.ofNat 64 i).toNat]? ≠
      some (((nowWord c) >>> (8 * i)).setWidth 8) →
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ NormalReturn c t ∧
      ¬ WordUnchanged c.p.entry t (c.physical recoveryOffset)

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

end Quic.CCLost.RISCV64
