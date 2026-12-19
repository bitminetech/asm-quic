import Proofs.Baseline
import Models.QuicGet24RISCV64Entry
import Reference.QuicGet24

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Candidate entry contract. Platform grants describe ordinary physical RAM,
translation stability and executable mappings; the caller supplies live,
aligned, nonwrapping, disjoint input and output regions. -/
structure Context where
  p : CallState
  input : Address
  output : Address
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  entry : EntryGrants p input output mapping footprint scope
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : Quic.RISCV64.WordRAM.StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  inputAligned : input.toNat % 8 = 0
  stack : Address
  stackReg : p.entry.regs.get? .x2 = some stack
  stackAligned : stack.toNat % 16 = 0
  inputExtent : (Quic.Baseline.Region.mk input 3).Valid
  outputExtent : (Quic.Baseline.Region.mk output 8).Valid
  codeExtent : (Quic.Baseline.Region.mk p.pc 32).Valid
  inputReadable : ∀ i, i < 3 → mapping.readable (input + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 32 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputInput : ∀ i, i < 8 → ∀ j, j < 3 →
    output + BitVec.ofNat 64 i ≠ input + BitVec.ofNat 64 j
  outputCode : ∀ i, i < 8 → ∀ j, j < 32 →
    output + BitVec.ofNat 64 i ≠ p.pc + BitVec.ofNat 64 j

def referenceWord (c : Context) : Address := BitVec.ofNat 64
  (Quic.Get24.reference (UInt8.ofBitVec c.p.a) (UInt8.ofBitVec c.p.b) (UInt8.ofBitVec c.p.c))

def outputByte (c : Context) (i : Nat) : BitVec 8 :=
  ((call10 c.p).mem[(c.p.physical + BitVec.ofNat 64 i).toNat]?).getD 0

def Execution : Prop := ∀ c : Context, (retireSteps 10).run c.p.entry = .ok true (call10 c.p)
def ReferenceGuarantee : Prop := ∀ c : Context, ∀ i, i < 8 →
  outputByte c i = ((referenceWord c >>> (8 * i)).setWidth 8)
def PriorIndependent : Prop := ∀ a b : Context, referenceWord a = referenceWord b →
  ∀ i, i < 8 → outputByte a i = outputByte b i

def FrameGuarantee : Prop := ∀ c : Context, ∀ index,
  (∀ i, i < 8 → index ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
  (call10 c.p).mem[index]? = c.p.entry.mem[index]?

def CallGuarantee : Prop := ∀ c : Context,
  (call10 c.p).regs.get? .x10 = some 0 ∧ (call10 c.p).regs.get? .PC = some c.p.target ∧
  (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x6 →
    reg ≠ .x7 → reg ≠ .x10 → (call10 c.p).regs.get? reg = c.p.entry.regs.get? reg)

/-- Static architectural projection; correspondence to an instrumented
full dispatcher and hardware timing is a separate named model assumption. -/
def observations (c : Context) : List Address × List Address :=
  ([c.p.pc, c.p.pc + 4, c.p.pc + 8, c.p.pc + 12, c.p.pc + 14,
    c.p.pc + 16, c.p.pc + 20, c.p.pc + 24, c.p.pc + 28, c.p.pc + 30],
   [c.input, c.input + 1, c.input + 2, c.output])
def PublicEquivalent (a b : Context) : Prop :=
  a.p.pc = b.p.pc ∧ a.input = b.input ∧ a.output = b.output
def PublicTrace : Prop := ∀ a b : Context, PublicEquivalent a b → observations a = observations b
def Coverage : Prop := bytes.length = 32 ∧ offsets.length = 10

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := CallGuarantee
  sufficientCapacity := FrameGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := PriorIndependent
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
  memoryOrdering := Execution
  terminationAndBounds := Execution
  progressAssumptions := Execution
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := Coverage
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := Coverage
  interactionReference := FrameGuarantee
  effectPaths := FrameGuarantee
  queuedOwnership := FrameGuarantee
  integrationClaims := CallGuarantee

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements
end Quic.Get24.RISCV64
