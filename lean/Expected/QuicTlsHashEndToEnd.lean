import Expected.QuicTlsHashCalleeImage
import Expected.QuicTlsHashARM64Trace
import Expected.QuicTlsHashX86_64Trace
import Expected.QuicTlsHashRISCV64Trace

noncomputable section
namespace Quic.TlsHash.LinkedProfiles

abbrev Address := BitVec 64

/-- Metadata available to the caller and loader. The transcript payload and
the scratch, prior digest and saved registers are excluded. -/
structure PublicCall where
  input : Address
  output : Address
  stack : Address
  resume : Address
  length : Nat

inductive CryptoAccess where
  | read (address : Address) (bytes : Nat)
  | write (address : Address) (bytes : Nat)

structure CryptoObservation where
  pc : Address
  nextPC : Address
  accesses : List CryptoAccess
  osCalls : Nat
  callbacks : Nat
  published : Nat

abbrev CryptoTrace := List CryptoObservation

def fits (base : Address) (extent : Nat) (address : Address) (width : Nat) : Prop :=
  base.toNat ≤ address.toNat ∧ address.toNat + width ≤ base.toNat + extent

/-- Complete callee trace contract. The environment supplies the execution
relation and the sound, complete architectural projection for the pinned
crypto module, including absence of all OS events. -/
structure CalleeTraceContract {State : Type} (exec : State → CryptoTrace → State → Prop)
    (ready : State → Prop) (returned : State → State → Prop) (key : State → PublicCall)
    (target : Address) (text stack stackReadableAbove : Nat) : Prop where
  finishes : ∀ s, ready s → ∃ trace t, exec s trace t
  result : ∀ s trace t, ready s → exec s trace t → returned s t
  bounded : ∀ s trace t, ready s → exec s trace t → trace.length ≤ 10000 * ((key s).length + 1)
  memory : ∀ s trace t, ready s → exec s trace t → ∀ event ∈ trace,
    fits target text event.pc 1 ∧
    ∀ access ∈ event.accesses, match access with
      | .read a n => fits (key s).input (24 + (key s).length) a n ∨ fits target text a n ∨
          fits ((key s).stack - BitVec.ofNat 64 stack) (stack + stackReadableAbove) a n
      | .write a n => fits (key s).output 32 a n ∨
          fits ((key s).stack - BitVec.ofNat 64 stack) stack a n
  inert : ∀ s trace t, ready s → exec s trace t → ∀ event ∈ trace,
    event.osCalls = 0 ∧ event.callbacks = 0 ∧ event.published = 0
  trace_eq : ∀ s t a b u v, ready s → ready t → key s = key t → exec s a u → exec t b v → a = b

def arm64Call (s : Arm64.State) : PublicCall :=
  let p := s.readReg64 .x0
  ⟨p, s.readReg64 .x1, s.sp, s.readReg64 .lr, (s.mem.read64 (p+16)).toNat⟩

def x86Call (s : X86.Cpu) : PublicCall :=
  let p := s.regs.rdi
  ⟨p, s.regs.rsi, s.regs.rsp, s.mem.readSize .q s.regs.rsp, (s.mem.readSize .q (p+16)).toNat⟩

open Quic.RISCV64.LinuxRAM in
def riscvCall (p : RISCV64.Placement) (s : RAMMachine) : PublicCall :=
  let input := RISCV64.tlsPointer s
  ⟨input, (s.regs.get? .x11).getD 0, RISCV64.stackPointer s, RISCV64.link s,
    (mappedBytes (RISCV64.view p s) (input+16) 8).toNat⟩

def Arm64Ready (os : OS) (slide : Address) (s : Arm64.State) : Prop :=
  s.pc = slide + arm64Callee os ∧ Arm64CalleeLoaded os slide s ∧ ARM64.ShaEntry s

def X86Ready (os : OS) (slide : Address) (s : X86.Cpu) : Prop :=
  s.rip = slide + x86Callee os ∧ X86CalleeLoaded os slide s ∧ X86_64.ShaEntry s

open Quic.RISCV64.LinuxRAM in
def RISCVReady (p : RISCV64.Placement) (slide : Address) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some (slide + riscvCallee) ∧ RISCV64CalleeLoaded p slide s ∧ RISCV64.ShaEntry p s

def Arm64Entry (os : OS) (slide : Address) (s : Arm64.State) : Prop :=
  ARM64.EntryConditions (slide + arm64Entry os) (arm64Delta os) s ∧ Arm64CalleeLoaded os slide s ∧
  ∀ i < arm64CalleeImage.size, ∀ j < 96,
    slide + arm64Callee os + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j

def X86Entry (os : OS) (slide : Address) (s : X86.Cpu) : Prop :=
  X86_64.EntryConditions (x86Profile os) (slide + x86Entry os) s ∧ X86CalleeLoaded os slide s ∧
  ∀ i < x86CalleeImage.size, X86_64.outside
    (slide + x86Callee os + BitVec.ofNat 64 i) (s.regs.rsp.toNat - 96) 96

open Quic.RISCV64.LinuxRAM in
def RISCVEntry (p : RISCV64.Placement) (slide : Address) (s : RAMMachine) : Prop :=
  RISCV64.EntryConditions p .linux (slide + riscvEntry) s ∧ RISCV64CalleeLoaded p slide s ∧
  ∀ i < riscvCalleeImage.size,
    ¬ RISCV64.callerWrites p s (p.physical (slide + riscvCallee + BitVec.ofNat 64 i)).toNat

def Arm64Trace (os : OS) (slide : Address) (exec : Arm64.State → CryptoTrace → Arm64.State → Prop)
    (s : Arm64.State) (pre : List ARM64.Observation) (crypto : CryptoTrace) (post : List ARM64.Observation) : Prop :=
  let base := slide + arm64Entry os
  ∃ entry resumed,
    ARM64.ObservedReplay (ARM64.program base) s pre entry ∧ pre.length = 10 ∧
    Arm64Ready os slide entry ∧ exec entry crypto resumed ∧
    ARM64.ObservedReplay (ARM64.program base) resumed post (ARM64.restoreFull base resumed) ∧ post.length = 7

def X86Trace (os : OS) (slide : Address) (exec : X86.Cpu → CryptoTrace → X86.Cpu → Prop)
    (s : X86.Cpu) (pre : List X86_64.Observation) (crypto : CryptoTrace) (post : List X86_64.Observation) : Prop :=
  let base := slide + x86Entry os
  let profile := x86Profile os
  ∃ entry resumed out,
    X86_64.ObservedReplay profile base s pre entry ∧ pre.length = 10 ∧
    X86Ready os slide entry ∧ exec entry crypto resumed ∧
    X86_64.ObservedReplay profile base resumed post out ∧ post.length = 8

open Quic.RISCV64.LinuxRAM in
def RISCVTrace (p : RISCV64.Placement) (slide : Address) (exec : RAMMachine → CryptoTrace → RAMMachine → Prop)
    (s : RAMMachine) (pre : List RISCV64.Observation) (crypto : CryptoTrace) (post : List RISCV64.Observation) : Prop :=
  let base := slide + riscvEntry
  ∃ entry resumed out,
    RISCV64.ObservedReplay .linux base s pre entry ∧ pre.length = 17 ∧
    RISCVReady p slide entry ∧ exec entry crypto resumed ∧
    RISCV64.ObservedReplay .linux base resumed post out ∧ post.length = 15

/-- The common trace exists and every pair of admitted completed executions
has the same projection. A host timing policy may interpret only this trace
and equal public environment inputs. -/
def CommonTrace {Observation : Type}
    (a b : List Observation → CryptoTrace → List Observation → Prop) : Prop :=
  (∃ pre crypto post, a pre crypto post ∧ b pre crypto post) ∧
  ∀ preA cryptoA postA preB cryptoB postB, a preA cryptoA postA → b preB cryptoB postB →
    preA = preB ∧ cryptoA = cryptoB ∧ postA = postB

def Arm64EndToEnd : Prop :=
  ∀ os slide exec, CalleeTraceContract exec (Arm64Ready os slide) ARM64.ShaReturn arm64Call
    (slide + arm64Callee os) arm64CalleeImage.size 416 0 →
    ∀ a b, Arm64Entry os slide a → Arm64Entry os slide b → ARM64.PublicEquivalent a b →
      (a.mem.read64 (a.readReg64 .x0 + 704 + 16)).toNat = (b.mem.read64 (b.readReg64 .x0 + 704 + 16)).toNat →
      CommonTrace (Arm64Trace os slide exec a) (Arm64Trace os slide exec b)

def X86EndToEnd : Prop :=
  ∀ os slide exec, CalleeTraceContract exec (X86Ready os slide) X86_64.ShaReturn x86Call
    (slide + x86Callee os) x86CalleeImage.size 504 8 →
    ∀ a b, X86Entry os slide a → X86Entry os slide b → X86_64.PublicEquivalent a b →
      (a.mem.readSize .q (a.regs.rdi + 704 + 16)).toNat = (b.mem.readSize .q (b.regs.rdi + 704 + 16)).toNat →
      CommonTrace (X86Trace os slide exec a) (X86Trace os slide exec b)

open Quic.RISCV64.LinuxRAM in
def RISCVEndToEnd : Prop :=
  ∀ p slide exec, CalleeTraceContract exec (RISCVReady p slide) (RISCV64.ShaReturn p) (riscvCall p)
    (slide + riscvCallee) riscvCalleeImage.size 480 0 →
    ∀ a b, RISCVEntry p slide a → RISCVEntry p slide b → RISCV64.PublicEquivalent a b →
      (mappedBytes (RISCV64.view p a) (RISCV64.tlsPointer a + 704 + 16) 8).toNat =
        (mappedBytes (RISCV64.view p b) (RISCV64.tlsPointer b + 704 + 16) 8).toNat →
      CommonTrace (RISCVTrace p slide exec a) (RISCVTrace p slide exec b)

def EndToEndTraceExpected : Prop := Arm64EndToEnd ∧ X86EndToEnd ∧ RISCVEndToEnd

end Quic.TlsHash.LinkedProfiles
