import Expected.QuicRingTidyRV
import Expected.QuicRingTidyARM64Bytes
import Expected.QuicRingTidyARM64Lease
import Expected.QuicRingTidyX86Bytes
import Expected.QuicRingTidyX86Lease
import Expected.QuicRingTidyRVBytes
import Expected.QuicRingTidyRVLease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline Quic.Put24.Contract

/-- The status, memory, ABI, observed leases and trace obligations quantify over
the admitted states of the independently fixed interpreter models. -/
structure Scope where
  image : List UInt8
  statusAndReturn : Prop
  output : Prop
  bounds : Prop
  observations : Prop
  disclosure : Prop
  timing : Prop
  noExternalEffects : Prop

/-- The leaf only prepares in-memory results within the caller's exclusive
borrow. The enclosing operation owns that state and controls publication. -/
def requirements (s : Scope) : Requirements where
  image := s.image
  referenceStatus := s.statusAndReturn
  sufficientCapacity := s.statusAndReturn
  referenceOutput := s.output ∧ ScanExpected
  priorContentsIndependent := s.disclosure
  rollback := s.statusAndReturn ∧ s.noExternalEffects
  commitPropagation := s.statusAndReturn ∧ s.noExternalEffects
  memoryBounds := s.bounds ∧ ByteEffectsExpected
  resourceOwnership := s.bounds ∧ s.noExternalEffects
  lifetime := s.statusAndReturn ∧ s.noExternalEffects
  noBorrowedPendingAccess := s.noExternalEffects
  cancellationSafety := s.noExternalEffects
  noDoubleRelease := s.noExternalEffects
  transferredObligations := s.noExternalEffects
  calleePreconditions := s.noExternalEffects
  callingConvention := s.statusAndReturn
  concurrency := s.bounds ∧ s.noExternalEffects
  memoryOrdering := s.noExternalEffects
  terminationAndBounds := s.statusAndReturn
  progressAssumptions := s.statusAndReturn ∧ s.noExternalEffects
  confidentialityClassification := s.disclosure ∧ s.observations
  publicControlAndAddresses := s.observations
  callerConfidentialityObligations := s.observations
  timingModel := s.timing
  permittedDisclosure := s.disclosure ∧ s.observations
  otherTimingClaims := s.timing
  interactionReference := s.noExternalEffects
  effectPaths := s.statusAndReturn ∧ s.noExternalEffects
  queuedOwnership := s.noExternalEffects
  integrationClaims := s.noExternalEffects

def Duration {Event : Type} (retire : Nat) (cost : Event → Nat) (events : List Event) : Nat :=
  retire * events.length + (events.map cost).sum

def PublicMemory (left right : ByteMemory) (metadata records : Nat) : Prop :=
  loadWord left metadata = loadWord right metadata ∧
  loadWord left (metadata + 8) = loadWord right (metadata + 8) ∧
  loadWord left (metadata + 16) = loadWord right (metadata + 16) ∧
  ∀ i, i < loadWord left metadata → liveAt left records i = liveAt right records i

def PortableDisclosure : Prop :=
  ∀ (left right : ByteMemory) (metadata records metadataExtent recordsExtent : Nat),
    Layout metadata records metadataExtent recordsExtent
      (loadWord left metadata) (loadWord left (metadata + 8)) (loadWord left (metadata + 16)) →
    PublicMemory left right metadata records →
    ∀ a, metadata + 8 ≤ a → a < metadata + 24 →
      memoryAfter left metadata records a = memoryAfter right metadata records a

inductive ArmOS where | linux | windows | macos
def ArmOS.profile : ArmOS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

inductive X86OS where | linux | windows | macos
def X86OS.profile : X86OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

/-- Only ordinary private-state load/store, integer and leaf control
instructions. Fetch/decode and loaded code identity are separately checked. -/
def ordinaryArm : Arm64.Instr → Bool
  | .ldr .. | .str .. | .cbz .. | .bitfield .. | .addSubShift .. | .logicalImm ..
  | .bCond .. | .addSubImm .. | .condSelect .. | .b .. | .moveWide .. => true
  | .ret (.gpr i) => i == 30
  | _ => false

def ordinaryX86 (i : X86.Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .shift .. | .jcc .. | .jmp (.rel _) | .ret => true
  | _ => false

def ordinaryRV : LeanRV64D.instruction → Bool
  | .C_LD .. | .SHIFTIOP .. | .C_ADD .. | .C_SRLI .. | .C_ANDI ..
  | .C_BEQZ .. | .C_BNEZ .. | .C_ADDI .. | .BTYPE .. | .C_LI ..
  | .C_J .. | .C_SD .. => true
  | .C_JR (.Regidx i) => i == 1
  | _ => false

def ArmTiming : Prop :=
  ∀ (base : ARM64.Word) (a b : Arm64.State) (retire : Nat) (cost : ARM64.TraceEvent → Nat),
    ARM64.ExecutionEntry base a → ARM64.ExecutionEntry base b → ARM64.PublicEqual a b →
    ∃ es fs t u, ARM64.Fetched (ARM64.program base) es a t ∧ ARM64.Fetched (ARM64.program base) fs b u ∧
      t.pc = ARM64.reg a 30 ∧ u.pc = ARM64.reg b 30 ∧ Duration retire cost es = Duration retire cost fs

def X86Timing : Prop :=
  ∀ (base : X86.Val) (a b : X86.Cpu) (retire : Nat) (cost : X86_64.TraceEvent → Nat),
    X86_64.ExecutionEntry base a → X86_64.ExecutionEntry base b → X86_64.PublicEqual a b →
    ∃ es fs t u, X86_64.Fetched base es a t ∧ X86_64.Fetched base fs b u ∧
      t.rip = a.mem.readSize .q a.regs.rsp ∧ u.rip = b.mem.readSize .q b.regs.rsp ∧
      Duration retire cost es = Duration retire cost fs

def RVTiming : Prop :=
  ∀ (a b : RISCV64.Call) (retire : Nat) (cost : RISCV64.TraceEvent → Nat),
    RISCV64.FullEntry a → RISCV64.FullEntry b → RISCV64.PublicEqual a b →
    ∃ leftPre leftScan leftPost rightPre rightScan rightPost t u v w,
      RISCV64.Fetched a.base RISCV64.executePrefix leftPre a.entry a.prefix ∧
      RISCV64.Fetched b.base RISCV64.executePrefix rightPre b.entry b.prefix ∧
      RISCV64.Fetched a.base RISCV64.executeScan leftScan a.prefix t ∧
      RISCV64.Fetched b.base RISCV64.executeScan rightScan b.prefix u ∧
      RISCV64.Fetched a.base RISCV64.executeSuffix leftPost t v ∧
      RISCV64.Fetched b.base RISCV64.executeSuffix rightPost u w ∧
      v.regs.get? .PC = some a.target ∧ w.regs.get? .PC = some b.target ∧
      Duration retire cost (leftPre ++ leftScan ++ leftPost) =
        Duration retire cost (rightPre ++ rightScan ++ rightPost)

def arm (os : ArmOS) : Scope where
  image := (ARM64.words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  statusAndReturn := ARM64.LinkedExecutionExpected os.profile
  output := ARM64.ByteCorrespondenceExpected
  bounds := ARM64.ObservedDataLeaseExpected
  observations := ARM64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure ∧ ARM64.TraceScratchExpected
  timing := ArmTiming
  noExternalEffects := ARM64.DecodeExpected ∧ ARM64.instructions.all ordinaryArm = true

def x86 (os : X86OS) : Scope where
  image := X86_64.byteImage
  statusAndReturn := X86_64.TightLinkedExecutionExpected os.profile
  output := X86_64.ByteCorrespondenceExpected
  bounds := X86_64.ObservedDataLeaseExpected
  observations := X86_64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure
  timing := X86Timing
  noExternalEffects := (X86_64.encoding.map Prod.snd).all ordinaryX86 = true

def rv64 : Scope where
  image := RISCV64.byteImage
  statusAndReturn := RISCV64.LinkedFullExecutionExpected
  output := RISCV64.ByteCorrespondenceExpected
  bounds := RISCV64.ObservedDataLeaseExpected
  observations := RISCV64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure
  timing := RVTiming
  noExternalEffects := RISCV64.DecodeExpected ∧ (RISCV64.sites.map Prod.snd).all ordinaryRV = true

def LinuxArm64Expected : Prop := Equal (requirements (arm .linux))
def WindowsArm64Expected : Prop := Equal (requirements (arm .windows))
def MacosArm64Expected : Prop := Equal (requirements (arm .macos))
def LinuxX86Expected : Prop := Equal (requirements (x86 .linux))
def WindowsX86Expected : Prop := Equal (requirements (x86 .windows))
def MacosX86Expected : Prop := Equal (requirements (x86 .macos))
def LinuxRV64Expected : Prop := Equal (requirements rv64)

end Quic.RingTidy.Registered
