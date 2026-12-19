import Models.QuicVgetRISCV64
import Requirements.QuicVget

noncomputable section
namespace Quic.Vget.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Context where
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  initial : RAMMachine
  base : Address
  input : Address
  capacity : Address
  output : Address
  physical : Address
  target : Address
  stack : Address
  upper : BitVec 16
  status : BitVec 64
  mode : SATPMode

def available (c : Context) : Address := mappedBytes c.mapping c.capacity 8
def readByte (c : Context) (a : Word) : BitVec 8 := mappedBytes c.mapping a 1
def selectedWidth (c : Context) : Nat := width (available c) (readByte c) c.input

/-- The output's aligned virtual extent has a contiguous ordinary-RAM backing.
    The stable grants exclude aliases with code, inputs or translation state. -/
structure Entry (c : Context) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ sites,
    c.scope (relativeAddress c.base i) 4 (.InstructionFetch ()) ∧
    c.scope (relativeAddress c.base i) 2 (.InstructionFetch ()) ∧
    c.scope (relativeAddress c.base i + 2) 2 (.InstructionFetch ())
  inputScope : ∀ i, i < min (available c).toNat 8 →
    c.scope (relativeAddress c.input i) 1 (.Load .Data)
  capacityScope : c.scope c.capacity 8 (.Load .Data)
  pc : c.initial.regs.get? .PC = some c.base
  inputReg : c.initial.regs.get? .x10 = some c.input
  capacityReg : c.initial.regs.get? .x11 = some c.capacity
  outputReg : c.initial.regs.get? .x12 = some c.output
  link : c.initial.regs.get? .x1 = some c.target
  stackReg : c.initial.regs.get? .x2 = some c.stack
  baseAligned : c.base.toNat % 2 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  stackAligned : c.stack.toNat % 16 = 0
  inputAligned : c.input.toNat % 8 = 0
  capacityAligned : c.capacity.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  inputRegion : (Quic.Baseline.Region.mk c.input (available c).toNat).Valid
  capacityRegion : (Quic.Baseline.Region.mk c.capacity 8).Valid
  outputRegion : (Quic.Baseline.Region.mk c.output 16).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base imageBytes.length).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 16).Valid
  inputOutput : (Quic.Baseline.Region.mk c.input (available c).toNat).Disjoint ⟨c.output, 16⟩
  capacityOutput : (Quic.Baseline.Region.mk c.capacity 8).Disjoint ⟨c.output, 16⟩
  codeOutput : (Quic.Baseline.Region.mk c.base imageBytes.length).Disjoint ⟨c.output, 16⟩
  outputUnprotected : ∀ i < 16, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmaskedInput : ∀ i, i < min (available c).toNat 8 →
    (transform_effective_address (.Virtaddr (relativeAddress c.input i)) (.Load .Data)).run c.initial =
      .ok (.Virtaddr (relativeAddress c.input i)) c.initial
  unmaskedCapacity : (transform_effective_address (.Virtaddr c.capacity) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.capacity) c.initial
  readInput : ∀ i, i < min (available c).toNat 8 →
    OrdinaryRead c.mapping c.initial (relativeAddress c.input i) 1 (.Load .Data)
  readCapacity : OrdinaryRead c.mapping c.initial c.capacity 8 (.Load .Data)
  writeWidth : OrdinaryWordWrite c.initial c.output c.physical
  writeValue : OrdinaryWordWrite c.initial (relativeAddress c.output 8) (relativeAddress c.physical 8)
  fetchAt : ∀ offset ∈ sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (halfword offset) (if offset = 58 then c.upper else halfword (offset + 2))

def referenceMemory (c : Context) :=
  writeReference (available c) (readByte c) c.input c.initial.mem fun w v =>
    (patchWord (patchWord c.initial c.physical w) (relativeAddress c.physical 8) v).mem

def expectedTrace (c : Context) : List TraceEvent :=
  let pure (off : Nat) : TraceEvent := (relativeAddress c.base off, none, none)
  path c.base c.input c.capacity c.output (available c) (selectedWidth c)
    0 [2] 4 [8, 12, 14, 18] [pure 56, pure 58]
    22 [24] ([28], [32]) 36 [40, 42, 46, 48] 50 [pure 52, pure 54]

def observeAt (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  match (pc - base).toNat with
  | 0 => pure (pc, some (← s.regs.get? .x11, 8), none)
  | 4 => pure (pc, some (← s.regs.get? .x10, 1), none)
  | 22 => pure (pc, none, some (← s.regs.get? .x12, 8))
  | 36 => pure (pc, some (← s.regs.get? .x17, 1), none)
  | 50 => pure (pc, none, some (relativeAddress (← s.regs.get? .x12) 8, 8))
  | _ => pure (pc, none, none)

inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeAt base s = some head)
      (instruction : (retireFetched executeSite).run s = .ok true t)
      (remaining : Fetched base t trace u) : Fetched base s (head :: trace) u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.target ∧
  t.regs.get? .x10 = some (statusWord (available c) (readByte c) c.input) ∧
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
    r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → t.regs.get? r = c.initial.regs.get? r)

def expectedSteps : Nat := 62

def Contract : Prop := ∀ c, Entry c →
  ∃ t, Fetched c.base c.initial (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ expectedSteps

def PublicTrace : Prop := ∀ a b : Context, Entry a → Entry b →
  a.base = b.base → a.input = b.input → a.capacity = b.capacity → a.output = b.output →
  a.target = b.target → available a = available b → selectedWidth a = selectedWidth b →
  expectedTrace a = expectedTrace b

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes.map UInt8.ofBitVec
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
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := Contract
  otherTimingClaims := PublicTrace
  interactionReference := Contract
  effectPaths := Contract
  queuedOwnership := Contract
  integrationClaims := Contract

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vget.RISCV64
