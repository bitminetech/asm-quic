import Models.QuicCCAckedRISCV64

noncomputable section
namespace Quic.CCAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  entry : RAMMachine
  base : Address
  cc : Address
  sentPtr : Address
  sizePtr : Address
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
  a = p.sentPtr ∨ a = p.sizePtr ∨ a = p.cc + recoveryOffset ∨
    a = p.cc + windowOffset ∨ a = p.cc + thresholdOffset

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  physicalWindow : Address
  physicalRead : Address → Address
  windowBacking : physicalRead (p.cc + windowOffset) = physicalWindow
  pc : p.entry.regs.get? .PC = some p.base
  cc : p.entry.regs.get? .x10 = some p.cc
  sent : p.entry.regs.get? .x11 = some p.sentPtr
  sizeReg : p.entry.regs.get? .x12 = some p.sizePtr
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
  stateExtent : AlignedExtent p.cc stateSize
  sentExtent : AlignedExtent p.sentPtr 8
  sizeExtent : AlignedExtent p.sizePtr 8
  codeExtent : (Quic.Baseline.Region.mk p.base bytes.length).Valid
  separateCode : Apart p.cc stateSize p.base bytes.length
  separateSent : Apart p.cc stateSize p.sentPtr 8
  separateSize : Apart p.cc stateSize p.sizePtr 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  fetch : ∀ s, ProtectedFrame footprint p.entry s → ∀ i ∈ offsets,
    InitialFetchGranules map s (relativeAddress p.base i) (halfword i) (highHalf map p.base i)
  load : ∀ s, ProtectedFrame footprint p.entry s → ∀ a, ReadAddress p a →
    WordUnchanged p.entry s (physicalRead a) → LoadGrant map s a (physicalRead a)
  store : ∀ s, ProtectedFrame footprint p.entry s →
    OrdinaryWordWrite s (p.cc + windowOffset) physicalWindow
  physicalSeparate : ∀ i, i < 8 → ¬ footprint (physicalWindow + BitVec.ofNat 64 i).toNat

def before (c : Context) : CongestionState := snapshot (fun a => mappedBytes c.map a 8) c.p.cc
def sentWord (c : Context) : Word := mappedBytes c.map c.p.sentPtr 8
def ackedSize (c : Context) : Word := mappedBytes c.map c.p.sizePtr 8


def referenceMemory (c : Context) :=
  let result := transition (before c) (sentWord c) (ackedSize c)
  if updatesWindow (before c) (sentWord c) (ackedSize c) then
    (patchWord c.p.entry c.physicalWindow result.state.window).mem
  else c.p.entry.mem

def expectedTrace (c : Context) : List TraceEvent :=
  let atSite := relativeAddress c.p.base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) : TraceEvent := (atSite off, some (a, 8), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  let prior := before c
  let bytesAcked := ackedSize c
  let product := datagramSize * bytesAcked.toNat
  let ok := [pure 104, pure 108]
  let invalid := [pure 112, pure 116]
  let commit := [pure 92, pure 96] ++
    (if updatesWindow prior (sentWord c) bytesAcked then
      [write 100 (c.p.cc + windowOffset)] ++ ok
    else invalid)
  [read 0 c.p.sentPtr, read 4 (c.p.cc + recoveryOffset), pure 8] ++
  (if outsideRecovery prior (sentWord c) then
    [read 12 c.p.sizePtr, read 16 (c.p.cc + windowOffset), read 20 (c.p.cc + thresholdOffset), pure 24] ++
      (if avoidance prior then
        [pure 28] ++
          (if prior.window = 0 then invalid
           else [pure 32, pure 36, pure 40] ++
             (if limit ≤ product then invalid
              else ([44, 48, 52] ++
                divisionSites [56, 60, 64, 68] [72, 76, 80] [84] prior.window 64
                  (BitVec.ofNat 64 product) ++ [88]).map pure ++ commit))
       else commit)
   else ok)

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 4 => pure (pc, some ((← s.regs.get? .x10) + 16, 8), none)
  | 12 => pure (pc, some (← s.regs.get? .x12, 8), none)
  | 16 => pure (pc, some (← s.regs.get? .x10, 8), none)
  | 20 => pure (pc, some ((← s.regs.get? .x10) + 8, 8), none)
  | 100 => pure (pc, none, some (← s.regs.get? .x10, 8))
  | _ => pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some (transition (before c) (sentWord c) (ackedSize c)).status ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → t.regs.get? reg = c.p.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 640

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

end Quic.CCAcked.RISCV64
