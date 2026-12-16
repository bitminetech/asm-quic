import Models.RISCV64Resident
import Models.QuicStreamResetAckedRISCV64
import Proofs.Baseline

noncomputable section
namespace Quic.StreamResetAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def imageHalf (offset : Nat) : BitVec 16 :=
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

def highHalf (mapping : LinuxMapping) (base : Address) (offset : Nat) : BitVec 16 :=
  if offset + 4 ≤ bytes.length then imageHalf (offset + 2)
  else mappedBytes mapping (base + BitVec.ofNat 64 (offset + 2)) 2

/-- The caller supplies separate, live ABI regions and the Linux/Sail ordinary
RAM mapping. The protected physical footprint covers code and page
tables. The aligned Sail fetch granule at the final compressed instruction can
include two bytes following the function, whose values are unconstrained. -/
structure Context where
  p : CallState
  mapping : LinuxMapping
  footprint : Nat → Prop
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  pc : p.entry.regs.get? .PC = some p.pc
  flagsReg : p.entry.regs.get? .x10 = some p.flags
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
  mode : ∀ s, ControlsAgree p.entry s →
    ∃ m, (translationMode .User).run s = .ok m s
  flagsAligned : p.flags.toNat % 8 = 0
  flagsExtent : (Quic.Baseline.Region.mk p.flags 8).Valid
  physicalExtent : (Quic.Baseline.Region.mk p.physical 8).Valid
  codeExtent : (Quic.Baseline.Region.mk p.pc bytes.length).Valid
  flagsReadable : ∀ i, i < 8 → mapping.readable (p.flags + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < bytes.length → mapping.executable (p.pc + BitVec.ofNat 64 i)
  flagsCode : ∀ i j, i < 8 → j < bytes.length →
    p.flags + BitVec.ofNat 64 i ≠ p.pc + BitVec.ofNat 64 j
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  fetch : ∀ s, ResidentFrame footprint p.entry s → ∀ i, i ∈ offsets →
    InitialFetchGranules mapping s (p.pc + BitVec.ofNat 64 i)
      (imageHalf i) (highHalf mapping p.pc i)
  /-- The invocation's input snapshot is available only while all eight
  physical input bytes still equal their entry values. -/
  load : ∀ s, ResidentFrame footprint p.entry s →
    (∀ i, i < 8 → s.mem[(p.physical + BitVec.ofNat 64 i).toNat]? =
      p.entry.mem[(p.physical + BitVec.ofNat 64 i).toNat]?) →
    (transform_effective_address (.Virtaddr p.flags) (.Load .Data)).run s =
      .ok (.Virtaddr p.flags) s ∧
    (translateAddr (.Virtaddr p.flags) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr p.physical, .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr p.physical) 8 false false false).run s =
      .ok (.Ok (mappedBytes mapping p.flags 8)) s
  prior : p.prior = mappedBytes mapping p.flags 8
  store : ∀ s, ResidentFrame footprint p.entry s → OrdinaryWordWrite s p.flags p.physical

def referenceWord (c : Context) : Address :=
  Quic.StreamResetAcked.mark (mappedBytes c.mapping c.p.flags 8)

def outputByte (c : Context) (i : Nat) : Option (BitVec 8) :=
  (call5 c.p).mem[(c.p.physical + BitVec.ofNat 64 i).toNat]?

def Execution : Prop := ∀ c : Context, (retireSteps 5).run c.p.entry = .ok true (call5 c.p)
def ReferenceGuarantee : Prop := ∀ c : Context, ∀ i, i < 8 →
  outputByte c i = some ((referenceWord c >>> (8 * i)).setWidth 8)
def PriorIndependent : Prop := ∀ a b : Context, referenceWord a = referenceWord b →
  ∀ i, i < 8 → outputByte a i = outputByte b i
def ExactEffect : Prop := ∀ c : Context,
  (call5 c.p).mem = (patchWord c.p.entry c.p.physical (referenceWord c)).mem
def FrameGuarantee : Prop := ∀ c : Context, ∀ index,
  (∀ i, i < 8 → index ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
  (call5 c.p).mem[index]? = c.p.entry.mem[index]?
def CallGuarantee : Prop := ∀ c : Context,
  (call5 c.p).regs.get? .x10 = some Quic.StreamResetAcked.status ∧ (call5 c.p).regs.get? .PC = some c.p.target ∧
  (∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → (call5 c.p).regs.get? reg = c.p.entry.regs.get? reg)

def Observations : Prop := ∀ c : Context,
  observedPCs c.p = offsets.map (fun i => some (c.p.pc + BitVec.ofNat 64 i)) ∧
  observedAddresses c.p = [some c.p.flags, some c.p.flags]
def PublicTrace : Prop := ∀ a b : Context, a.p.pc = b.p.pc → a.p.flags = b.p.flags →
  observedPCs a.p = observedPCs b.p ∧ observedAddresses a.p = observedAddresses b.p
def Coverage : Prop := bytes.length = 16 ∧ offsets.length = 5 ∧ Observations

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

end Quic.StreamResetAcked.RISCV64
