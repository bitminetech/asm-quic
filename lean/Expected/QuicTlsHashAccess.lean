import Expected.QuicTlsHashEndToEnd

namespace Quic.TlsHash.X86_64
open X86

/-- The six spill slots, internal CALL return word, and incoming RET word. -/
def StackWordInCaller (sp : Val) : Option WordAccess → Prop
  | none => True
  | some (.read address) =>
      address = sp ∨ ∃ n < 6, address = sp - BitVec.ofNat 64 (8 * (n+1))
  | some (.write address) =>
      address = sp - 96 ∨ ∃ n < 6, address = sp - BitVec.ofNat 64 (8 * (n+1))

end Quic.TlsHash.X86_64

namespace Quic.TlsHash.LinkedProfiles

def Arm64Access (frame : Address) : Option ARM64.PairAccess → Prop
  | none => True
  | some (.read a) | some (.write a) => fits frame 96 a 16

def X86Access (sp : Address) : Option X86_64.WordAccess → Prop
  | none => True
  | some (.read a) => fits (sp - 96) 104 a 8
  | some (.write a) => fits (sp - 96) 96 a 8

def RISCVAccess (frame : Address) : Option RISCV64.WordAccess → Prop
  | none => True
  | some (.read a) | some (.write a) => fits frame 112 a 8

/-- The deployment owner supplies a nonwrapping complete architectural stack
footprint, including the incoming x86-64 return word. -/
def StackExtent (sp : Address) (below above : Nat) : Prop :=
  below ≤ sp.toNat ∧ sp.toNat + above ≤ 2^64

def Arm64CallerAccesses : Prop :=
  ∀ os slide exec a pre crypto post, Arm64Entry os slide a →
    StackExtent a.sp 512 0 → Arm64Trace os slide exec a pre crypto post →
    (∀ c tr t, Arm64Ready os slide c → exec c tr t → ARM64.ShaReturn c t) →
    ∀ event ∈ pre ++ post, Arm64Access (a.sp - 96) event.access

def X86CallerAccesses : Prop :=
  ∀ os slide exec a pre crypto post, X86Entry os slide a →
    StackExtent a.regs.rsp 600 8 → X86Trace os slide exec a pre crypto post →
    (∀ c tr t, X86Ready os slide c → exec c tr t → X86_64.ShaReturn c t) →
    ∀ event ∈ pre ++ post, X86Access a.regs.rsp event.access

open Quic.RISCV64.LinuxRAM in
def RISCVCallerAccesses : Prop :=
  ∀ p slide exec a pre crypto post, RISCVEntry p slide a →
    StackExtent (RISCV64.stackPointer a) 592 0 → RISCVTrace p slide exec a pre crypto post →
    (∀ c tr t, RISCVReady p slide c → exec c tr t → RISCV64.ShaReturn p c t) →
    ∀ event ∈ pre ++ post, RISCVAccess (RISCV64.frameBase a) event.access

def CallerAccessExpected : Prop := Arm64CallerAccesses ∧ X86CallerAccesses ∧ RISCVCallerAccesses

end Quic.TlsHash.LinkedProfiles
