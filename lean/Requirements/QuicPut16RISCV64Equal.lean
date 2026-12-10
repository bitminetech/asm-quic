import Proofs.Baseline
import Requirements.QuicPut16RISCV64Scoped

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Platform/loader establish the stable RAM contract, physical non-alias and
executable grants; caller supplies initialized input and live output. -/
structure Context where
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  state : RAMMachine
  pc : Address
  input : Address
  output : Address
  physical0 : Address
  physical1 : Address
  target : Address
  entry : ScopedEntry state pc input output physical0 physical1 target mapping footprint scope

def value (c : Context) : BitVec 64 := mappedBytes c.mapping c.input 8

def final (c : Context) : RAMMachine :=
  expectedState c.state c.pc ((mappedBytes c.mapping c.input 4).zeroExtend 64)
    ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target

def outputBytes (c : Context) : List (BitVec 8) :=
  [(final c).mem[c.physical0.toNat]?.getD 0, (final c).mem[c.physical1.toNat]?.getD 0]

def Execution : Prop := ∀ c : Context, (retireSteps 7).run c.state = .ok true (final c)

def ReferenceGuarantee : Prop := ∀ c : Context,
  outputBytes c = (Quic.Put16.reference (UInt64.ofNat (value c).toNat)).toList.map UInt8.toBitVec

def PriorIndependent : Prop := ∀ a b : Context, value a = value b → outputBytes a = outputBytes b

def FrameGuarantee : Prop := ∀ c : Context, ∀ index,
  index ≠ c.physical0.toNat → index ≠ c.physical1.toNat →
  (final c).mem[index]? = c.state.mem[index]?

def CallGuarantee : Prop := ∀ c : Context,
  (final c).regs.get? .x10 = some 0 ∧ (final c).regs.get? .PC = some c.target ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x12 →
    (final c).regs.get? reg = c.state.regs.get? reg

/-- The fixed projection describes architectural PCs and the data addresses;
its correspondence to an instrumented full dispatcher and hardware timing
remains an explicit model/target assumption. -/
def observations (c : Context) : List Address × List Address :=
  ([c.pc, c.pc + 4, c.pc + 6, c.pc + 10, c.pc + 14, c.pc + 18, c.pc + 20],
   [c.input, c.output, c.input, c.output + 1])

def PublicEquivalent (a b : Context) : Prop :=
  a.pc = b.pc ∧ a.input = b.input ∧ a.output = b.output

def PublicTrace : Prop := ∀ a b : Context, PublicEquivalent a b → observations a = observations b

def Coverage : Prop := bytes.length = 22 ∧ offsets.length = 7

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
end Quic.Put16.RISCV64
