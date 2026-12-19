import Models.QuicRingFreeRISCV64
import Proofs.Baseline

noncomputable section
namespace Quic.RingFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def imageHalf (offset : Nat) : BitVec 16 :=
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then imageHalf (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset + 2)) 2

/-- The caller supplies separate, live ABI regions and the Linux/Sail ordinary
RAM mapping. The protected physical footprint covers code, input and page
tables. The aligned Sail fetch granule at the final compressed instruction can
include two bytes following the function, whose values are unconstrained. -/
structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  inputReg : p.entry.regs.get? .x10 = some p.input
  outputReg : p.entry.regs.get? .x11 = some p.output
  linkReg : p.entry.regs.get? .x1 = some p.target
  stack : Address
  stackReg : p.entry.regs.get? .x2 = some stack
  stackAligned : stack.toNat % 16 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Address, p.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  inputAligned : p.input.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  inputExtent : (Quic.Baseline.Region.mk p.input 2224).Valid
  outputExtent : (Quic.Baseline.Region.mk p.output 8).Valid
  codeExtent : (Quic.Baseline.Region.mk p.pc bytes.length).Valid
  inputReadable : ∀ i, i < 2224 → mapping.readable (p.input + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < bytes.length → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 8 → j < 2224 →
    p.output + BitVec.ofNat 64 i ≠ p.input + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 8 → j < bytes.length →
    p.output + BitVec.ofNat 64 i ≠ p.pc + BitVec.ofNat 64 j
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (highHalf mapping p.pc i)
  loadScope : ∀ off : Address, off = 0x8a8 ∨ off = 0x898 →
    scope (p.input + off) 8 (.Load .Data)
  load : ∀ off : Address, off = 0x8a8 ∨ off = 0x898 →
    OrdinaryRead mapping p.entry (p.input + off) 8 (.Load .Data)
  unmasked : ∀ off : Address, off = 0x8a8 ∨ off = 0x898 →
    (transform_effective_address (.Virtaddr (p.input + off)) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (p.input + off)) p.entry
  count : p.count = mappedBytes mapping (p.input + 0x8a8) 8
  capacity : p.capacity = mappedBytes mapping (p.input + 0x898) 8
  output : OrdinaryWordWrite p.entry p.output p.physical

def referenceWord (c : Context) : Address :=
  (Quic.RingFree.available (UInt64.ofBitVec (mappedBytes c.mapping (c.p.input + 0x8a8) 8))
    (UInt64.ofBitVec (mappedBytes c.mapping (c.p.input + 0x898) 8))).toBitVec

def outputByte (c : Context) (i : Nat) : Option (BitVec 8) :=
  (call7 c.p).mem[(c.p.physical + BitVec.ofNat 64 i).toNat]?

def Execution : Prop := ∀ c : Context, (retireSteps 7).run c.p.entry = .ok true (call7 c.p)
def ReferenceGuarantee : Prop := ∀ c : Context, ∀ i, i < 8 →
  outputByte c i = some ((referenceWord c >>> (8 * i)).setWidth 8)
def PriorIndependent : Prop := ∀ a b : Context, referenceWord a = referenceWord b →
  ∀ i, i < 8 → outputByte a i = outputByte b i
def ExactEffect : Prop := ∀ c : Context,
  (call7 c.p).mem = (patchWord c.p.entry c.p.physical (referenceWord c)).mem
def FrameGuarantee : Prop := ∀ c : Context, ∀ index,
  (∀ i, i < 8 → index ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
  (call7 c.p).mem[index]? = c.p.entry.mem[index]?
def CallGuarantee : Prop := ∀ c : Context,
  (call7 c.p).regs.get? .x10 = some 0 ∧ (call7 c.p).regs.get? .PC = some c.p.target ∧
  (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x12 →
    reg ≠ .x13 → reg ≠ .x14 → (call7 c.p).regs.get? reg = c.p.entry.regs.get? reg)

def Observations : Prop := ∀ c : Context,
  observedPCs c.p = offsets.map (fun i => some (c.p.pc + BitVec.ofNat 64 i)) ∧
  observedAddresses c.p = [some (c.p.input + 0x8a8), some (c.p.input + 0x898), some c.p.output]
def PublicTrace : Prop := ∀ a b : Context, a.p.pc = b.p.pc → a.p.input = b.p.input →
  a.p.output = b.p.output →
  observedPCs a.p = observedPCs b.p ∧ observedAddresses a.p = observedAddresses b.p
def Coverage : Prop := bytes.length = 22 ∧ offsets.length = 7 ∧ Observations

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := CallGuarantee
  sufficientCapacity := CallGuarantee
  referenceOutput := ReferenceGuarantee
  priorContentsIndependent := PriorIndependent
  rollback := ExactEffect
  commitPropagation := ExactEffect
  memoryBounds := FrameGuarantee ∧ Observations
  resourceOwnership := ExactEffect
  lifetime := ExactEffect
  noBorrowedPendingAccess := ExactEffect
  cancellationSafety := ExactEffect
  noDoubleRelease := ExactEffect
  transferredObligations := ExactEffect
  calleePreconditions := CallGuarantee
  callingConvention := CallGuarantee
  concurrency := FrameGuarantee
  memoryOrdering := ExactEffect
  terminationAndBounds := Execution
  progressAssumptions := Execution
  confidentialityClassification := PublicTrace
  publicControlAndAddresses := PublicTrace
  callerConfidentialityObligations := PublicTrace
  timingModel := Coverage
  permittedDisclosure := ReferenceGuarantee
  otherTimingClaims := Coverage
  interactionReference := ExactEffect
  effectPaths := ExactEffect
  queuedOwnership := ExactEffect
  integrationClaims := ExactEffect

def EqualExpected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.RingFree.RISCV64
