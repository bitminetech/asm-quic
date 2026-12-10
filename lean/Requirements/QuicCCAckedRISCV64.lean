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

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM map footprint scope
  wordPlatform : StableWordRAM footprint
  physicalWindow : Address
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
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  stateExtent : AlignedExtent p.cc stateSize
  sentExtent : AlignedExtent p.sentPtr 8
  sizeExtent : AlignedExtent p.sizePtr 8
  codeExtent : (Quic.Baseline.Region.mk p.base bytes.length).Valid
  separateCode : Apart p.cc stateSize p.base bytes.length
  separateSent : Apart p.cc stateSize p.sentPtr 8
  separateSize : Apart p.cc stateSize p.sizePtr 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  codeScope : ∀ i ∈ offsets,
    scope (relativeAddress p.base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ offsets, InitialFetchGranules map p.entry (relativeAddress p.base i)
    (halfword i) (highHalf map p.base i)
  readScope : ∀ a, a = p.sentPtr ∨ a = p.sizePtr ∨ a = p.cc + recoveryOffset ∨
    a = p.cc + windowOffset ∨ a = p.cc + thresholdOffset →
    scope a 8 (.Load .Data)
  readable : ∀ a, a = p.sentPtr ∨ a = p.sizePtr ∨ a = p.cc + recoveryOffset ∨
    a = p.cc + windowOffset ∨ a = p.cc + thresholdOffset →
    OrdinaryRead map p.entry a 8 (.Load .Data)
  unmasked : ∀ a, a = p.sentPtr ∨ a = p.sizePtr ∨ a = p.cc + recoveryOffset ∨
    a = p.cc + windowOffset ∨ a = p.cc + thresholdOffset →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run p.entry = .ok (.Virtaddr a) p.entry
  writable : OrdinaryWordWrite p.entry (p.cc + windowOffset) physicalWindow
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
      (step : (retireFetched LeanRV64D.Functions.execute).run s = .ok true t)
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
