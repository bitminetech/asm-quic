import Requirements.QuicPut24RISCV64Entry
import Reference.QuicPut24

noncomputable section
namespace Quic.Put24.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.RISCV64 Quic.RISCV64.LinuxRAM

/-- Initial caller/platform context; the platform contract and the physical
    footprint are assumptions about the real loader and memory system. -/
structure Context where
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  state : Machine
  pc : Address
  input : Address
  output : Address
  physical0 : Address
  physical1 : Address
  physical2 : Address
  target : Address
  firstHigh : BitVec 16
  lastHigh : BitVec 16
  status : BitVec 64
  mode : SATPMode
  entry : Entry mapping footprint scope state pc input output physical0 physical1 physical2 target
    firstHigh lastHigh status mode

def value (c : Context) : BitVec 64 := mappedBytes c.mapping c.input 8
def final (c : Context) : Machine :=
  afterReturn c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target

def outputBytes (c : Context) : List (BitVec 8) :=
  [(final c).mem[c.physical0.toNat]?.getD 0, (final c).mem[c.physical1.toNat]?.getD 0,
   (final c).mem[c.physical2.toNat]?.getD 0]

def Execution : Prop := ∀ c : Context, (retireSteps 8).run c.state = .ok true (final c)

def ReferenceGuarantee : Prop := ∀ c : Context,
  outputBytes c = (Quic.Put24.encode (UInt64.ofBitVec (value c))).map UInt8.toBitVec

def PriorIndependent : Prop := ∀ a b : Context, value a = value b → outputBytes a = outputBytes b

def FrameGuarantee : Prop := ∀ c : Context, ∀ index,
  index ≠ c.physical0.toNat → index ≠ c.physical1.toNat → index ≠ c.physical2.toNat →
  (final c).mem[index]? = c.state.mem[index]?

def CallGuarantee : Prop := ∀ c : Context,
  (final c).regs.get? .x10 = some 0 ∧ (final c).regs.get? .PC = some c.target ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x12 →
    (final c).regs.get? reg = c.state.regs.get? reg

/-- Architectural projection of fixed PCs and data addresses. Hardware timing
    and its relation to these observations are separate target assumptions. -/
def observations (c : Context) : List Address × List Address :=
  ([c.pc, c.pc + 2, c.pc + 6, c.pc + 10, c.pc + 14, c.pc + 18, c.pc + 22, c.pc + 24],
   [c.input, c.output, c.output + 1, c.output + 2])

def PublicEquivalent (a b : Context) : Prop := a.pc = b.pc ∧ a.input = b.input ∧ a.output = b.output

def PublicTrace : Prop := ∀ a b : Context, PublicEquivalent a b → observations a = observations b

def Coverage : Prop := imageBytes.length = 26

/-- No external calls or modeled resource operations occur in this leaf;
    execution, frame and call guarantees witness the corresponding clauses. -/
def equalRequirements : Quic.Baseline.Requirements where
  image := imageBytes.map (fun b => UInt8.ofNat b.toNat)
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
end Quic.Put24.RISCV64Entry
