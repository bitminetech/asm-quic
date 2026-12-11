import Reference.QuicCCAckedRFC
import Requirements.QuicCCAckedRISCV64

noncomputable section
namespace Quic.CCAckedRFC.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.CCAcked

def gate : List UInt8 :=
  [0x83, 0xb6, 0x06, 0x00, 0x63, 0x86, 0x06, 0x00, 0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00]

def bytes := gate ++ CCAcked.RISCV64.bytes
def halfword (off : Nat) : BitVec 16 := gate[off + 1]!.toBitVec ++ gate[off]!.toBitVec
def offsets : List Nat := [0, 4, 8, 12]
def bodyBase (base : Word) : Word := relativeAddress base 16

def loaded (entry : RAMMachine) (base flag : Word) : RAMMachine :=
  let next := relativeAddress base 4
  put (put (put entry .nextPC next) .x13 flag) .PC next

def continued (entry : RAMMachine) (base flag : Word) : RAMMachine :=
  let dest := bodyBase base
  put (put (put (loaded entry base flag) .nextPC (relativeAddress base 8)) .nextPC dest) .PC dest

structure Context where
  body : CCAcked.RISCV64.Context
  entry : RAMMachine
  base : Address
  flagPtr : Address
  bodyBaseEq : body.p.base = bodyBase base
  bodyEntryEq : body.p.entry = continued entry base (mappedBytes body.map flagPtr 8)
  pc : entry.regs.get? .PC = some base
  flagReg : entry.regs.get? .x13 = some flagPtr
  codeExtent : (Quic.Baseline.Region.mk base bytes.length).Valid
  separateGate : Apart body.p.cc stateSize base gate.length
  flagExtent : AlignedExtent flagPtr 8
  separateFlag : Apart body.p.cc stateSize flagPtr 8
  readScope : body.scope flagPtr 8 (.Load .Data)
  readable : OrdinaryRead body.map entry flagPtr 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr flagPtr) (.Load .Data)).run entry =
    .ok (.Virtaddr flagPtr) entry
  gateAligned : ∀ i ∈ offsets, Sail.BitVec.access (relativeAddress base i) 0 = 0#1
  gateScope : ∀ i ∈ offsets,
    body.scope (relativeAddress base i) 4 (.InstructionFetch ()) ∧
    body.scope (relativeAddress base i) 2 (.InstructionFetch ()) ∧
    body.scope (relativeAddress base i + 2) 2 (.InstructionFetch ())
  gateImage : ∀ i ∈ offsets, InitialFetchGranules body.map entry (relativeAddress base i)
    (halfword i) (halfword (i + 2))

def underused (c : Context) : Word := mappedBytes c.body.map c.flagPtr 8

def referenceMemory (c : Context) :=
  if underused c = 0#64 then CCAcked.RISCV64.referenceMemory c.body else c.entry.mem

def expectedTrace (c : Context) : List TraceEvent :=
  [(c.base, some (c.flagPtr, 8), none), (relativeAddress c.base 4, none, none)] ++
    (if underused c = 0#64 then CCAcked.RISCV64.expectedTrace c.body
     else [(relativeAddress c.base 8, none, none), (relativeAddress c.base 12, none, none)])

def observeGate (base : Word) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  if pc = base then return (pc, some (← s.regs.get? .x13, 8), none)
  else return (pc, none, none)

/-- The gate and the unchanged NewReno body both retire from mapped memory
using the same Sail dispatcher. The entry to the body is the branch target. -/
inductive Fetched (base : Word) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head : TraceEvent} {trace : List TraceEvent}
      (observation : observeGate base s = some head)
      (step : (retireFetched CCAcked.RISCV64.executeSite).run s = .ok true t)
      (tail : Fetched base t trace u) : Fetched base s (head :: trace) u
  | body {s u : RAMMachine} {trace : List TraceEvent} (atBody : s.regs.get? .PC = some (bodyBase base))
      (steps : CCAcked.RISCV64.Fetched (bodyBase base) s trace u) :
      Fetched base s trace u

def NormalReturn (c : Context) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some c.body.p.target ∧
  t.regs.get? .x10 = some (transition (CCAcked.RISCV64.before c.body) (CCAcked.RISCV64.sentWord c.body)
    (CCAcked.RISCV64.ackedSize c.body) (underused c)).status ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 →
    t.regs.get? reg = c.entry.regs.get? reg

def Contract : Prop := ∀ c : Context,
  ∃ t, Fetched c.base c.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧
    NormalReturn c t ∧ (expectedTrace c).length ≤ 642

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

end Quic.CCAckedRFC.RISCV64
