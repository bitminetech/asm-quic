import Expected.QuicTlsHashARM64
import Expected.QuicTlsHashX86_64
import Expected.QuicTlsHashRISCV64

noncomputable section
namespace Quic.TlsHash.LinkedProfiles

/-- The development runners pinned by trusted/artifacts-31357f2/runners.json,
with manifest SHA-256 87d80d08e0e52510bf3f55fbb3866b85c6d10ce05d5d03e095036a782474ded3.
Addresses below are linked virtual addresses before a uniform load slide. -/
inductive OS where
  | linux
  | macos
  | windows

def arm64Entry : OS → BitVec 64
  | .linux => 0x24a720
  | .macos => 0x10000b400
  | .windows => 0x1400142f0

def arm64Callee : OS → BitVec 64
  | .linux => 0x2535e0
  | .macos => 0x1000142c0
  | .windows => 0x140009660

def arm64Word : OS → BitVec 32
  | .linux | .macos => 0x940023a7
  | .windows => 0x97ffd4d3

def arm64Delta : OS → BitVec 64
  | .linux | .macos => 0x8e9c
  | .windows => -0xacb4

def x86Entry : OS → BitVec 64
  | .linux => 0x23a690
  | .macos => 0x10000bca0
  | .windows => 0x140015f90

def x86Callee : OS → BitVec 64
  | .linux => 0x2431c0
  | .macos => 0x1000147d0
  | .windows => 0x140009230

def x86Profile : OS → X86_64.LinkProfile
  | .linux | .macos => .unix
  | .windows => .windows

def riscvEntry : BitVec 64 := 0x503f0
def riscvCallee : BitVec 64 := 0x57f90

def Arm64Architectural : Prop :=
  ∀ (os : OS) (slide : BitVec 64) (run : Arm64.State → Arm64.State → Prop) (s : Arm64.State),
    ARM64.EntryConditions (slide + arm64Entry os) (arm64Delta os) s →
    ARM64.ShaContract run (slide + arm64Callee os) →
    ARM64.CallerOutcome (slide + arm64Entry os) (arm64Delta os) run s

def X86Architectural : Prop :=
  ∀ (os : OS) (slide : BitVec 64) (run : X86.Cpu → X86.Cpu → Prop) (s : X86.Cpu),
    X86_64.EntryConditions (x86Profile os) (slide + x86Entry os) s →
    (∀ c, c.rip = slide + x86Callee os → X86_64.ShaEntry c → ∃ t, run c t ∧ X86_64.ShaReturn c t) →
    X86_64.CallerOutcome (x86Profile os) (slide + x86Entry os) run s

open Quic.RISCV64.LinuxRAM in
def RISCVArchitectural : Prop :=
  ∀ (p : RISCV64.Placement) (slide : BitVec 64) (run : RAMMachine → RAMMachine → Prop) (s : RAMMachine),
    RISCV64.EntryConditions p .linux (slide + riscvEntry) s →
    (∀ c, c.regs.get? .PC = some (slide + riscvCallee) → RISCV64.ShaEntry p c →
      ∃ t, run c t ∧ RISCV64.ShaReturn p c t) →
    RISCV64.CallerOutcome p .linux (slide + riscvEntry) run s

def LinkedArchitecturalExpected : Prop :=
  (∀ os, Arm64.decode (arm64Word os) = some (.bl (arm64Delta os))) ∧
  Arm64Architectural ∧ X86Architectural ∧ RISCVArchitectural

end Quic.TlsHash.LinkedProfiles
