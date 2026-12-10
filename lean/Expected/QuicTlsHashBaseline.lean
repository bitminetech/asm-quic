import Expected.QuicTlsHashAccess

noncomputable section
namespace Quic.TlsHash.LinkedProfiles

/-- In scope are successful calls with the independently bounded ByteList
header and digest extent. Every admitted execution succeeds and preserves
all cells outside the documented private stack and 32 digest bytes. -/
def Arm64Return (initial out : Arm64.State) : Prop :=
  out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧
    out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
    (∀ r : Fin 11, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
      initial.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val)))) ∧
    (∀ a, (∀ j < 96, a ≠ initial.sp - 96 + BitVec.ofNat 64 j) →
      ARM64.OutOfWrites (initial.writeReg64 .sp (initial.sp - 96)) a →
      out.mem.cells a = initial.mem.cells a) ∧
    (∀ i < 32, UInt8.ofNat (out.mem.read8 (initial.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
      (ARM64.digest initial.mem (initial.readReg64 .x0 + 704 + 24)
        (initial.mem.read64 (initial.readReg64 .x0 + 704 + 16)).toNat).toList[i]!)

def X86Return (initial out : X86.Cpu) : Prop :=
  out.rip = initial.mem.readSize .q initial.regs.rsp ∧ out.regs.rsp = initial.regs.rsp + 8 ∧
    out.ms = none ∧ out.regs.rax = 0 ∧ X86_64.nonvolatile out = X86_64.nonvolatile initial ∧
    X86_64.memoryBytes out.mem (initial.regs.rdi + 616) 32 =
      (X86_64.digest initial.mem (initial.regs.rdi + 704)).toList ∧
    (∀ a, X86_64.outside a (initial.regs.rdi + 616).toNat 32 →
      X86_64.outside a (initial.regs.rsp.toNat - 600) 600 → out.mem.read a = initial.mem.read a)

open Quic.RISCV64.LinuxRAM in
def RISCVReturn (p : RISCV64.Placement) (initial out : RAMMachine) : Prop :=
  out.regs.get? .PC = some (RISCV64.link initial) ∧ out.regs.get? .x2 = initial.regs.get? .x2 ∧
    out.regs.get? .x10 = some 0 ∧ (∀ i < 13, RISCV64.savedGpr out i = RISCV64.savedGpr initial i) ∧
    RISCV64.dataBytes p out (RISCV64.tlsPointer initial + 616) 32 =
      (RISCV64.digest p initial (RISCV64.tlsPointer initial + 704)).toList ∧
    RISCV64.Frame initial out (RISCV64.allowedWrites p initial)

def CryptoAudit (key : PublicCall) (target : Address) (text stack above : Nat) (trace : CryptoTrace) : Prop :=
  trace.length ≤ 10000 * (key.length + 1) ∧
  ∀ event ∈ trace,
    fits target text event.pc 1 ∧
    (∀ access ∈ event.accesses, match access with
      | .read a n => fits key.input (24 + key.length) a n ∨ fits target text a n ∨
          fits (key.stack - BitVec.ofNat 64 stack) (stack + above) a n
      | .write a n => fits key.output 32 a n ∨ fits (key.stack - BitVec.ofNat 64 stack) stack a n) ∧
    event.osCalls = 0 ∧ event.callbacks = 0 ∧ event.published = 0

def Arm64RunGuarantee : Prop :=
  ∀ os slide exec, CalleeTraceContract exec (Arm64Ready os slide) ARM64.ShaReturn arm64Call
    (slide + arm64Callee os) arm64CalleeImage.size 416 0 →
    ∀ s entry resumed pre crypto post,
      Arm64Entry os slide s → StackExtent s.sp 512 0 →
      ARM64.ObservedReplay (ARM64.program (slide + arm64Entry os)) s pre entry → pre.length = 10 →
      Arm64Ready os slide entry → exec entry crypto resumed →
      ARM64.ObservedReplay (ARM64.program (slide + arm64Entry os)) resumed post
        (ARM64.restoreFull (slide + arm64Entry os) resumed) → post.length = 7 →
      Arm64Return s (ARM64.restoreFull (slide + arm64Entry os) resumed) ∧
      (∀ event ∈ pre ++ post, Arm64Access (s.sp - 96) event.access) ∧
      CryptoAudit (arm64Call entry) (slide + arm64Callee os) arm64CalleeImage.size 416 0 crypto ∧
      (ARM64.restoreFull (slide + arm64Entry os) resumed).trace = s.trace ∧
      pre.length + crypto.length + post.length ≤ 17 +
        10000 * ((s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat + 1)

def X86RunGuarantee : Prop :=
  ∀ os slide exec, CalleeTraceContract exec (X86Ready os slide) X86_64.ShaReturn x86Call
    (slide + x86Callee os) x86CalleeImage.size 504 8 →
    ∀ s entry resumed out pre crypto post,
      X86Entry os slide s → StackExtent s.regs.rsp 600 8 →
      X86_64.ObservedReplay (x86Profile os) (slide + x86Entry os) s pre entry → pre.length = 10 →
      X86Ready os slide entry → exec entry crypto resumed →
      X86_64.ObservedReplay (x86Profile os) (slide + x86Entry os) resumed post out → post.length = 8 →
      X86Return s out ∧
      (∀ event ∈ pre ++ post, X86Access s.regs.rsp event.access) ∧
      CryptoAudit (x86Call entry) (slide + x86Callee os) x86CalleeImage.size 504 8 crypto ∧
      pre.length + crypto.length + post.length ≤ 18 +
        10000 * ((s.mem.readSize .q (s.regs.rdi + 704 + 16)).toNat + 1)

open Quic.RISCV64.LinuxRAM in
def RISCVRunGuarantee : Prop :=
  ∀ p slide exec, CalleeTraceContract exec (RISCVReady p slide) (RISCV64.ShaReturn p) (riscvCall p)
    (slide + riscvCallee) riscvCalleeImage.size 480 0 →
    ∀ s entry resumed out pre crypto post,
      RISCVEntry p slide s → StackExtent (RISCV64.stackPointer s) 592 0 →
      RISCV64.ObservedReplay .linux (slide + riscvEntry) s pre entry → pre.length = 17 →
      RISCVReady p slide entry → exec entry crypto resumed →
      RISCV64.ObservedReplay .linux (slide + riscvEntry) resumed post out → post.length = 15 →
      RISCVReturn p s out ∧
      (∀ event ∈ pre ++ post, RISCVAccess (RISCV64.frameBase s) event.access) ∧
      CryptoAudit (riscvCall p entry) (slide + riscvCallee) riscvCalleeImage.size 480 0 crypto ∧
      pre.length + crypto.length + post.length ≤ 32 +
        10000 * ((mappedBytes (RISCV64.view p s) (RISCV64.tlsPointer s + 704 + 16) 8).toNat + 1)

def arm64Transcript (s : Arm64.State) : ByteArray :=
  let p := s.readReg64 .x0 + 704
  ARM64.bytes s.mem (p + 24) (s.mem.read64 (p + 16)).toNat

def x86Transcript (s : X86.Cpu) : ByteArray :=
  let p := s.regs.rdi + 704
  (X86_64.memoryBytes s.mem (p + 24) (s.mem.readSize .q (p + 16)).toNat).toByteArray

open Quic.RISCV64.LinuxRAM in
def riscvTranscript (p : RISCV64.Placement) (s : RAMMachine) : ByteArray :=
  let input := RISCV64.tlsPointer s + 704
  (RISCV64.dataBytes p s (input + 24) (mappedBytes (RISCV64.view p s) (input + 16) 8).toNat).toByteArray

def Arm64ReferenceIndependence : Prop :=
  ∀ a b outA outB, Arm64Return a outA → Arm64Return b outB → arm64Transcript a = arm64Transcript b →
    outA.readReg64 .x0 = outB.readReg64 .x0 ∧
    ∀ i < 32, UInt8.ofNat (outA.mem.read8 (a.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
      UInt8.ofNat (outB.mem.read8 (b.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat

def X86ReferenceIndependence : Prop :=
  ∀ a b outA outB, X86Return a outA → X86Return b outB → x86Transcript a = x86Transcript b →
    outA.regs.rax = outB.regs.rax ∧
    X86_64.memoryBytes outA.mem (a.regs.rdi + 616) 32 =
      X86_64.memoryBytes outB.mem (b.regs.rdi + 616) 32

open Quic.RISCV64.LinuxRAM in
def RISCVReferenceIndependence : Prop :=
  ∀ p a b outA outB, RISCVReturn p a outA → RISCVReturn p b outB → riscvTranscript p a = riscvTranscript p b →
    outA.regs.get? .x10 = outB.regs.get? .x10 ∧
      RISCV64.dataBytes p outA (RISCV64.tlsPointer a + 616) 32 =
        RISCV64.dataBytes p outB (RISCV64.tlsPointer b + 616) 32

def ReferenceIndependence : Prop :=
  Arm64ReferenceIndependence ∧ X86ReferenceIndependence ∧ RISCVReferenceIndependence

/-- The x86 total-memory model has no external-effect stream. This
restriction makes explicit which instructions its bounded decode can issue. -/
def X86OrdinaryOp (i : X86.Instr) : Prop :=
  match i.op with
  | .push .q (.reg _) | .pop .q (.reg _) | .call (.rel _) | .ret => True
  | .lea .q .rdi _ | .lea .q .rsi _ => True
  | .bin .add .q (.reg .rsp) (.imm 40) | .bin .sub .q (.reg .rsp) (.imm 40) => True
  | _ => False

def X86NoSystemInstructions : Prop :=
  ∀ link base s i, X86_64.fetch link base s = some i → X86OrdinaryOp i

/-- A deployment-supplied timing policy may project a duration only from the
complete architectural observations and equal public environment inputs. -/
def TimingExpected : Prop :=
  ∀ {Observation PublicEnvironment : Type} (a b : List Observation → CryptoTrace → List Observation → Prop),
    CommonTrace a b →
    ∀ (duration : PublicEnvironment → List Observation → CryptoTrace → List Observation → Nat)
      (environment : PublicEnvironment) preA cryptoA postA preB cryptoB postB,
      a preA cryptoA postA → b preB cryptoB postB →
      duration environment preA cryptoA postA = duration environment preB cryptoB postB

/-- Conditional single-invocation baseline for the seven linked developer
profiles. The trace contract is a supplied assumption for the exact SHA
implementation; the platform owns mapping, buffer lifetime, external
synchronization, and any physical timing interpretation. -/
structure BaselineExpected : Prop where
  linkedForms : LinkedArchitecturalExpected
  calleeIdentity : CalleeImageExpected
  publicControlAndAddresses : EndToEndTraceExpected
  arm64AllRuns : Arm64RunGuarantee
  x86AllRuns : X86RunGuarantee
  x86NoSystemInstructions : X86NoSystemInstructions
  riscvAllRuns : RISCVRunGuarantee
  priorContentsIndependent : ReferenceIndependence
  timingModel : TimingExpected

end Quic.TlsHash.LinkedProfiles
