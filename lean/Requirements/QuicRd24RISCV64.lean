import Models.QuicRd24RISCV64

noncomputable section
namespace Quic.Rd24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  entry : RAMMachine
  base : Address
  input : Address
  count : Address
  output : Address
  stack : Address
  target : Address

structure Context where
  p : Call
  map : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry map footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  physical : Address
  pc : p.entry.regs.get? .PC = some p.base
  input : p.entry.regs.get? .x10 = some p.input
  count : p.entry.regs.get? .x11 = some p.count
  output : p.entry.regs.get? .x12 = some p.output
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
  inputExtent : AlignedExtent p.input (mappedBytes map p.count 8).toNat
  countExtent : AlignedExtent p.count 8
  outputExtent : AlignedExtent p.output 8
  codeExtent : (Quic.Baseline.Region.mk p.base bytes.length).Valid
  separateCode : Apart p.output 8 p.base bytes.length
  separateInput : Apart p.output 8 p.input (mappedBytes map p.count 8).toNat
  separateCount : Apart p.output 8 p.count 8
  codeAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress p.base i) 0 = 0#1
  codeScope : ∀ i ∈ offsets,
    scope (relativeAddress p.base i) 4 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i) 2 (.InstructionFetch ()) ∧
    scope (relativeAddress p.base i + 2) 2 (.InstructionFetch ())
  code : ∀ i ∈ offsets, InitialFetchGranules map p.entry (relativeAddress p.base i)
    (halfword i) (highHalf map p.base i)
  countScope : scope p.count 8 (.Load .Data)
  countReadable : OrdinaryRead map p.entry p.count 8 (.Load .Data)
  countUnmasked : (transform_effective_address (.Virtaddr p.count) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.count) p.entry
  wireScope : sufficient (mappedBytes map p.count 8) → ∀ i, i < 3 →
    scope (relativeAddress p.input i) 1 (.Load .Data)
  wireReadable : sufficient (mappedBytes map p.count 8) → ∀ i, i < 3 →
    OrdinaryRead map p.entry (relativeAddress p.input i) 1 (.Load .Data)
  wireUnmasked : sufficient (mappedBytes map p.count 8) → ∀ i, i < 3 →
    (transform_effective_address (.Virtaddr (relativeAddress p.input i)) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (relativeAddress p.input i)) p.entry
  writable : OrdinaryWordWrite p.entry p.output physical
  physicalSeparate : ∀ i, i < 8 → ¬ footprint (physical + BitVec.ofNat 64 i).toNat

def available (c : Context) : Word := mappedBytes c.map c.p.count 8

def referenceMemory (c : Context) :=
  writeReference (available c) (fun a => mappedBytes c.map a 1) c.p.input c.p.entry.mem
    (fun word => (patchWord c.p.entry c.physical word).mem)

def expectedTrace (c : Context) : List TraceEvent :=
  let atSite := relativeAddress c.p.base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) (n : Nat) : TraceEvent := (atSite off, some (a, n), none)
  [read 0 c.p.count 8, pure 2, pure 4] ++
  (if sufficient (available c) then
    [read 8 c.p.input 1, read 12 (c.p.input + 1) 1, read 16 (c.p.input + 2) 1,
      pure 20, pure 22, pure 24, pure 26, (atSite 28, none, some (c.p.output, 8)), pure 30, pure 32]
   else [pure 34, pure 36])

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 8 => pure (pc, some (← s.regs.get? .x10, 1), none)
  | 12 => pure (pc, some ((← s.regs.get? .x10) + 1, 1), none)
  | 16 => pure (pc, some ((← s.regs.get? .x10) + 2, 1), none)
  | 28 => pure (pc, none, some (← s.regs.get? .x12, 8))
  | _ => pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (step : (retireFetched executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = some (statusWord (available c)) ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → t.regs.get? reg = c.p.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 13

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

end Quic.Rd24.RISCV64
