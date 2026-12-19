import Models.QuicVlenRISCV64
import Proofs.Baseline
import Reference.QuicVlen

noncomputable section
namespace Quic.Vlen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- The loader and platform establish scoped fetch, load, and store grants.
    The protected physical footprint includes input, code, and translation
    structures. Scope is stable across admitted register/RAM changes. -/
structure EntryContext where
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  initial : RAMMachine
  base : Address
  input : Address
  output : Address
  physical : Address
  target : Address
  stack : Address
  upper : BitVec 16
  status : BitVec 64
  mode : SATPMode

structure Entry (c : EntryContext) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ sites,
    c.scope (c.base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i + 2) 2 (.InstructionFetch ())
  inputScope : c.scope c.input 8 (.Load .Data)
  pc : c.initial.regs.get? .PC = some c.base
  inputReg : c.initial.regs.get? .x10 = some c.input
  outputReg : c.initial.regs.get? .x11 = some c.output
  link : c.initial.regs.get? .x1 = some c.target
  stackReg : c.initial.regs.get? .x2 = some c.stack
  baseAligned : c.base.toNat % 2 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  stackAligned : c.stack.toNat % 16 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  inputRegion : (Quic.Baseline.Region.mk c.input 8).Valid
  outputRegion : (Quic.Baseline.Region.mk c.output 8).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base 48).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 8).Valid
  inputOutput : (Quic.Baseline.Region.mk c.input 8).Disjoint (Quic.Baseline.Region.mk c.output 8)
  codeOutput : (Quic.Baseline.Region.mk c.base 48).Disjoint (Quic.Baseline.Region.mk c.output 8)
  outputUnprotected : ∀ i < 8, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  valueBound : (mappedBytes c.mapping c.input 8).toNat < 2 ^ 62
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmasked : (transform_effective_address (.Virtaddr c.input) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.input) c.initial
  read : OrdinaryRead c.mapping c.initial c.input 8 (.Load .Data)
  write : OrdinaryWordWrite c.initial c.output c.physical
  fetchAt : ∀ offset ∈ sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (halfword offset) (if offset = 46 then c.upper else halfword (offset + 2))

def value (c : EntryContext) : BitVec 64 := mappedBytes c.mapping c.input 8

def fuel (c : EntryContext) : Nat :=
  if (value c).toNat < 64 then 8 else if (value c).toNat < 16384 then 10 else
    if (value c).toNat < 1073741824 then 11 else 12

def final (c : EntryContext) := (run (fuel c)).run c.initial

def TerminationGuarantee : Prop :=
  ∀ c, Entry c → ∃ t pcs, final c = .ok (some pcs) t ∧ pcs.length = fuel c

def ReferenceGuarantee : Prop := ∀ c (entry : Entry c) t pcs,
  final c = .ok (some pcs) t →
  t.mem = (patchWord c.initial c.physical
    (BitVec.ofNat 64 (width (UInt64.ofBitVec (value c)) entry.valueBound))).mem

def FrameGuarantee : Prop := ∀ c, Entry c → ∀ t pcs,
  final c = .ok (some pcs) t → ∀ i : Nat,
  (∀ j < 8, i ≠ (c.physical + BitVec.ofNat 64 j).toNat) →
  t.mem[i]? = c.initial.mem[i]?

def CallGuarantee : Prop := ∀ c, Entry c → ∀ t pcs, final c = .ok (some pcs) t →
  t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some c.target ∧
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
    t.regs.get? r = c.initial.regs.get? r)

def observations (c : EntryContext) : Option (List Address × List Address) :=
  match final c with
  | .ok (some pcs) _ => some (pcs, [c.input, c.output])
  | _ => none

def PublicEquivalent (a b : EntryContext) : Prop :=
  a.base = b.base ∧ a.input = b.input ∧ a.output = b.output ∧ fuel a = fuel b

def PublicTrace : Prop := ∀ a b, Entry a → Entry b → PublicEquivalent a b →
  observations a = observations b

def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes.map (fun b => UInt8.ofNat b.toNat)
  referenceStatus := CallGuarantee
  sufficientCapacity := TerminationGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := ReferenceGuarantee
  rollback := CallGuarantee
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

end Quic.Vlen.RISCV64
