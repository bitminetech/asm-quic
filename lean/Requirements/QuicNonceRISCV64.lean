import Models.QuicNonceRISCV64RAM
import Proofs.Baseline
import Reference.QuicNonce

noncomputable section
namespace Quic.Nonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure Call where
  entry : RAMMachine
  pc : Address
  keys : Address
  number : Address
  output : Address
  physical : Address
  stack : Address
  target : Address

def inputSite (p : Call) (address : Address) (width : Nat) : Prop :=
  (address = p.keys + 16 ∧ width = 8) ∨
  (address = p.keys + 24 ∧ width = 4) ∨
  (address = p.number ∧ width = 8)

/-- These grants identify the platform's ordinary RAM edges. The physical
    footprint holds the code, inputs and translation structures. The separate
    output read grant projects the *current* physical byte for loop reads. -/
structure Context where
  p : Call
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 16 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  keysReg : p.entry.regs.get? .x10 = some p.keys
  numberReg : p.entry.regs.get? .x11 = some p.number
  outputReg : p.entry.regs.get? .x12 = some p.output
  linkReg : p.entry.regs.get? .x1 = some p.target
  stackReg : p.entry.regs.get? .x2 = some p.stack
  stackAligned : p.stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Address, p.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  keysAligned : p.keys.toNat % 8 = 0
  numberAligned : p.number.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  keysExtent : (Quic.Baseline.Region.mk p.keys 48).Valid
  numberExtent : (Quic.Baseline.Region.mk p.number 8).Valid
  outputExtent : (Quic.Baseline.Region.mk p.output 16).Valid
  physicalExtent : (Quic.Baseline.Region.mk p.physical 16).Valid
  codeExtent : (Quic.Baseline.Region.mk p.pc bytes.length).Valid
  keysReadable : ∀ i, i < 48 → mapping.readable (p.keys + BitVec.ofNat 64 i)
  numberReadable : ∀ i, i < 8 → mapping.readable (p.number + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < bytes.length → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputKeys : ∀ i j, i < 16 → j < 48 →
    p.output + BitVec.ofNat 64 i ≠ p.keys + BitVec.ofNat 64 j
  outputNumber : ∀ i j, i < 16 → j < 8 →
    p.output + BitVec.ofNat 64 i ≠ p.number + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 16 → j < bytes.length →
    p.output + BitVec.ofNat 64 i ≠ p.pc + BitVec.ofNat 64 j
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (halfword i) (highHalf mapping p.pc i)
  inputScope : ∀ a w, inputSite p a w → scope a w (.Load .Data)
  inputRead : ∀ a w, inputSite p a w → OrdinaryRead mapping p.entry a w (.Load .Data)
  inputAddress : ∀ a w, inputSite p a w →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run p.entry = .ok (.Virtaddr a) p.entry
  initialWord : OrdinaryWordWrite p.entry p.output p.physical
  write32 : ∀ t d, (d = 8 ∨ d = 12) → ProtectedFrame footprint p.entry t →
    OrdinaryWidth4Write t (p.output + d) (p.physical + d)
  initialByte : ∀ d, 4 ≤ d → d < 12 → OrdinaryByteWrite p.entry
    (p.output + BitVec.ofNat 64 d) (p.physical + BitVec.ofNat 64 d)
  readByte : ∀ t d, 4 ≤ d → d < 12 → ProtectedFrame footprint p.entry t →
    let a := p.output + BitVec.ofNat 64 d
    let pa := p.physical + BitVec.ofNat 64 d
    OrdinaryRead (outputByteView t a pa) t a 1 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t

def iv (c : Context) : Vector UInt8 12 :=
  Vector.ofFn fun i => UInt8.ofBitVec (c.mapping.byteAt (c.p.keys + BitVec.ofNat 64 (16 + i.val)))

def number (c : Context) : UInt64 := UInt64.ofBitVec (mappedBytes c.mapping c.p.number 8)

def loopOffsets : List Nat := [24,28,30,34,38,42,46,48,50]
def traceOffsets : List Nat :=
  [0,2,6,10,12,14,18,20] ++ (List.replicate 8 loopOffsets).flatten ++ [54,56]

def pcAfter (c : Context) (count : Nat) : Option Address :=
  match (retireSteps count).run c.p.entry with
  | .ok true s => s.regs.get? .PC
  | _ => none

def regAfter (c : Context) (count : Nat) (r : Register) : Option (RegisterType r) :=
  match (retireSteps count).run c.p.entry with
  | .ok true s => s.regs.get? r
  | _ => none

def AccessTrace (c : Context) : Prop :=
  (traceOffsets.zipIdx |>.map fun (_, n) => pcAfter c n) =
    traceOffsets.map (fun off => some (c.p.pc + BitVec.ofNat 64 off)) ∧
  (regAfter c 0 .x10).map (· + 16) = some (c.p.keys + 16) ∧
  (regAfter c 1 .x10).map (· + 24) = some (c.p.keys + 24) ∧
  regAfter c 2 .x11 = some c.p.number ∧
  regAfter c 3 .x12 = some c.p.output ∧
  (regAfter c 4 .x12).map (· + 8) = some (c.p.output + 8) ∧
  (regAfter c 5 .x12).map (· + 12) = some (c.p.output + 12) ∧
  ∀ i, i < 8 → regAfter c (10 + 9 * i) .x15 = some (c.p.output + BitVec.ofNat 64 (4 + i)) ∧
    regAfter c (13 + 9 * i) .x15 = some (c.p.output + BitVec.ofNat 64 (4 + i))

def RunContract : Prop := ∀ c : Context, ∃ t,
  (retireSteps 82).run c.p.entry = .ok true t ∧
  t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some c.p.target ∧ ControlsAgree c.p.entry t ∧
  (∀ i : Fin 16, t.mem[(c.p.physical + BitVec.ofNat 64 i.val).toNat]? =
    some ((outputByte (iv c) (number c) i).toBitVec)) ∧
  (∀ a : Nat, (∀ i, i < 16 → a ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
    t.mem[a]? = c.p.entry.mem[a]?) ∧ AccessTrace c

def completes : Prop := ∀ c : Context, ∃ t,
  (retireSteps 82).run c.p.entry = .ok true t ∧
  t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some c.p.target ∧ ControlsAgree c.p.entry t

def correctOutput : Prop := ∀ c : Context, ∃ t,
  (retireSteps 82).run c.p.entry = .ok true t ∧
  ∀ i : Fin 16, t.mem[(c.p.physical + BitVec.ofNat 64 i.val).toNat]? =
    some ((outputByte (iv c) (number c) i).toBitVec)

def memoryFrame : Prop := ∀ c : Context, ∃ t,
  (retireSteps 82).run c.p.entry = .ok true t ∧
  ∀ a : Nat, (∀ i, i < 16 → a ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
    t.mem[a]? = c.p.entry.mem[a]?

def traceAgreement : Prop := ∀ c : Context, AccessTrace c

def priorIndependent : Prop := ∀ c d : Context, iv c = iv d → number c = number d →
  ∃ t u, (retireSteps 82).run c.p.entry = .ok true t ∧ (retireSteps 82).run d.p.entry = .ok true u ∧
    ∀ i : Fin 16, t.mem[(c.p.physical + BitVec.ofNat 64 i.val).toNat]? =
      u.mem[(d.p.physical + BitVec.ofNat 64 i.val).toNat]?

def requirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := completes
  sufficientCapacity := completes
  referenceOutput := correctOutput
  priorContentsIndependent := priorIndependent
  rollback := memoryFrame
  commitPropagation := memoryFrame
  memoryBounds := traceAgreement ∧ memoryFrame
  resourceOwnership := memoryFrame
  lifetime := memoryFrame
  noBorrowedPendingAccess := memoryFrame
  cancellationSafety := memoryFrame
  noDoubleRelease := memoryFrame
  transferredObligations := memoryFrame
  calleePreconditions := completes
  callingConvention := completes
  concurrency := memoryFrame
  memoryOrdering := memoryFrame
  terminationAndBounds := completes
  progressAssumptions := completes
  confidentialityClassification := traceAgreement
  publicControlAndAddresses := traceAgreement
  callerConfidentialityObligations := traceAgreement
  timingModel := traceAgreement
  permittedDisclosure := correctOutput ∧ memoryFrame
  otherTimingClaims := traceAgreement
  interactionReference := memoryFrame
  effectPaths := traceAgreement ∧ memoryFrame
  queuedOwnership := memoryFrame
  integrationClaims := memoryFrame

def EqualExpected : Prop := Quic.Baseline.Equal requirements

end Quic.Nonce.RISCV64
