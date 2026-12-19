import Proofs.Baseline
import Models.QuicVputRISCV64
import Requirements.QuicVput

noncomputable section
namespace Quic.Vput.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure EntryContext where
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

def value (c : EntryContext) : Address := mappedBytes c.mapping c.input 8
def available (c : EntryContext) : Address := mappedBytes c.mapping c.capacity 8

/-- The output's aligned virtual extent has a contiguous ordinary-RAM backing.
    The stable grants exclude aliases with code, inputs or translation state. -/
structure Entry (c : EntryContext) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ sites,
    c.scope (c.base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i + 2) 2 (.InstructionFetch ())
  inputScope : c.scope c.input 8 (.Load .Data)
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
  inputRegion : (Quic.Baseline.Region.mk c.input 8).Valid
  capacityRegion : (Quic.Baseline.Region.mk c.capacity 8).Valid
  outputRegion : (Quic.Baseline.Region.mk c.output 16).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base 82).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 16).Valid
  inputOutput : (Quic.Baseline.Region.mk c.input 8).Disjoint ⟨c.output, 16⟩
  capacityOutput : (Quic.Baseline.Region.mk c.capacity 8).Disjoint ⟨c.output, 16⟩
  codeOutput : (Quic.Baseline.Region.mk c.base 82).Disjoint ⟨c.output, 16⟩
  outputUnprotected : ∀ i < 16, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  valueBound : (value c).toNat < 2 ^ 62
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmaskedInput : (transform_effective_address (.Virtaddr c.input) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.input) c.initial
  unmaskedCapacity : (transform_effective_address (.Virtaddr c.capacity) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.capacity) c.initial
  readInput : OrdinaryRead c.mapping c.initial c.input 8 (.Load .Data)
  readCapacity : OrdinaryRead c.mapping c.initial c.capacity 8 (.Load .Data)
  writeWidth : OrdinaryWordWrite c.initial c.output c.physical
  writeByte : ∀ i < 8, OrdinaryByteWrite c.initial (wireAddress c.output i) (wireAddress c.physical i)
  fetchAt : ∀ offset ∈ sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (halfword offset) (if offset = 80 then c.upper else halfword (offset + 2))

def fuel (c : EntryContext) : Nat :=
  let w := widthClass (value c)
  let beforeCapacity := if w = 1 then 4 else if w = 2 then 9 else if w = 4 then 14 else 15
  beforeCapacity + if fits (value c) (available c) then 7 + 5 * w else 4

def final (c : EntryContext) := (run (fuel c)).run c.initial

def TerminationGuarantee : Prop := ∀ c, Entry c → ∃ t trace, final c = .ok (some trace) t

def ReferenceGuarantee : Prop := ∀ c (entry : Entry c) t trace,
  final c = .ok (some trace) t →
  match result (UInt64.ofBitVec (value c)) (UInt64.ofBitVec (available c)) entry.valueBound with
  | .error status => t.regs.get? .x10 = some status.toBitVec ∧ t.mem = c.initial.mem
  | .ok wire => t.regs.get? .x10 = some 0 ∧
    (∀ i < 8, t.mem[(c.physical + BitVec.ofNat 64 i).toNat]? =
      some ((BitVec.ofNat 64 wire.length >>> (8 * i)).setWidth 8)) ∧
    (∀ i (h : i < wire.length), t.mem[(wireAddress c.physical i).toNat]? = some wire[i].toBitVec)

def FrameGuarantee : Prop := ∀ c, Entry c → ∀ t trace,
  final c = .ok (some trace) t → ∀ a,
  (∀ i < 8 + widthClass (value c), a ≠ (c.physical + BitVec.ofNat 64 i).toNat) →
  t.mem[a]? = c.initial.mem[a]?

def CallGuarantee : Prop := ∀ c, Entry c → ∀ t trace,
  final c = .ok (some trace) t →
  t.regs.get? .PC = some c.target ∧
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = c.initial.regs.get? r)

def observations (c : EntryContext) : Option (List Observation) :=
  match final c with
  | .ok trace _ => trace
  | _ => none

def PublicEquivalent (a b : EntryContext) : Prop :=
  a.base = b.base ∧ a.input = b.input ∧ a.capacity = b.capacity ∧
  a.output = b.output ∧ a.target = b.target ∧
  widthClass (value a) = widthClass (value b) ∧ available a = available b

def PublicTrace : Prop := ∀ a b, Entry a → Entry b → PublicEquivalent a b →
  observations a = observations b

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes.map UInt8.ofBitVec
  referenceStatus := ReferenceGuarantee
  sufficientCapacity := TerminationGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
  rollback := ReferenceGuarantee
  commitPropagation := ReferenceGuarantee
  memoryBounds := FrameGuarantee
  resourceOwnership := FrameGuarantee
  lifetime := FrameGuarantee
  noBorrowedPendingAccess := FrameGuarantee
  cancellationSafety := FrameGuarantee
  noDoubleRelease := FrameGuarantee
  transferredObligations := FrameGuarantee
  calleePreconditions := CallGuarantee
  callingConvention := CallGuarantee
  concurrency := FrameGuarantee
  memoryOrdering := CallGuarantee
  terminationAndBounds := TerminationGuarantee
  progressAssumptions := TerminationGuarantee
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := PublicTrace
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := PublicTrace
  interactionReference := CallGuarantee
  effectPaths := ReferenceGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.Vput.RISCV64
