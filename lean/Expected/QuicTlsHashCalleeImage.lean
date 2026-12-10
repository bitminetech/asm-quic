import Expected.QuicTlsHashLinkedProfiles

noncomputable section
namespace Quic.TlsHash.LinkedProfiles

/-- Identity of the complete linked text slice from the crypto SHA-256 entry
up to the following HMAC symbol. The slice includes constants and padding. -/
structure CalleeImage where
  size : Nat
  sha256 : List UInt8

def CalleeImage.Matches (image : CalleeImage) (bytes : ByteArray) : Prop :=
  bytes.size = image.size ∧
    (EthLib.Cryptography.Hash.Sha256.hash32 bytes).toList = image.sha256

def arm64CalleeImage : CalleeImage :=
  ⟨896,
   [0x8c, 0x34, 0x1c, 0xfd, 0xb8, 0xad, 0x9f, 0x28,
    0xa3, 0xc8, 0x40, 0x08, 0xc8, 0x99, 0x3b, 0xa7,
    0x9f, 0x10, 0x59, 0xac, 0x31, 0x65, 0x39, 0xae,
    0xe0, 0x48, 0x85, 0xfc, 0xbb, 0x17, 0x47, 0x44]⟩

def x86CalleeImage : CalleeImage :=
  ⟨1200,
   [0xb0, 0x22, 0x38, 0x77, 0x87, 0xec, 0xad, 0xcf,
    0x7a, 0x4b, 0x1b, 0xdd, 0x10, 0xde, 0xca, 0xba,
    0xa2, 0xca, 0xbf, 0xf7, 0xcc, 0xfa, 0x15, 0x8e,
    0x2b, 0x24, 0xd5, 0xf1, 0x77, 0x5a, 0x3a, 0x31]⟩

def riscvCalleeImage : CalleeImage :=
  ⟨1344,
   [0xfe, 0xdb, 0x57, 0x78, 0x02, 0xd6, 0x0a, 0x6a,
    0x60, 0x6f, 0xff, 0x69, 0xf6, 0xc5, 0x1e, 0x41,
    0x8a, 0xf8, 0xdc, 0xd7, 0xb3, 0x5f, 0x11, 0x4f,
    0x37, 0x12, 0xf3, 0x60, 0x1b, 0xde, 0x19, 0xd8]⟩

def Arm64CalleeLoaded (os : OS) (slide : BitVec 64) (s : Arm64.State) : Prop :=
  let address := slide + arm64Callee os
  address.toNat + arm64CalleeImage.size ≤ 2^64 ∧
    s.mem.canExec address arm64CalleeImage.size = true ∧
    arm64CalleeImage.Matches (ARM64.bytes s.mem address arm64CalleeImage.size)

def X86CalleeLoaded (os : OS) (slide : BitVec 64) (s : X86.Cpu) : Prop :=
  let address := slide + x86Callee os
  address.toNat + x86CalleeImage.size ≤ 2^64 ∧
    x86CalleeImage.Matches (X86_64.memoryBytes s.mem address x86CalleeImage.size).toByteArray

open Quic.RISCV64.LinuxRAM in
def RISCV64CalleeLoaded (p : RISCV64.Placement) (slide : BitVec 64) (s : RAMMachine) : Prop :=
  let address := slide + riscvCallee
  address.toNat + riscvCalleeImage.size ≤ 2^64 ∧
    (∀ i < riscvCalleeImage.size, p.executable (address + BitVec.ofNat 64 i)) ∧
    riscvCalleeImage.Matches (RISCV64.dataBytes p s address riscvCalleeImage.size).toByteArray

end Quic.TlsHash.LinkedProfiles

namespace Quic.TlsHash.LinkedProfiles

/-- The incoming environment interprets `run` as retirement of the selected
crypto implementation. Its assumed functional contract applies only when
the exact linked target and its hashed text slice are present. -/
def Arm64ImageBound : Prop :=
  ∀ (os : OS) (slide : BitVec 64) (run : Arm64.State → Arm64.State → Prop) (s : Arm64.State),
    ARM64.EntryConditions (slide + arm64Entry os) (arm64Delta os) s →
    Arm64CalleeLoaded os slide s →
    (∀ i < arm64CalleeImage.size, ∀ j < 96,
      slide + arm64Callee os + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j) →
    (∀ c, c.pc = slide + arm64Callee os → Arm64CalleeLoaded os slide c → ARM64.ShaEntry c →
      ∃ t, run c t ∧ ARM64.ShaReturn c t) →
    ARM64.CallerOutcome (slide + arm64Entry os) (arm64Delta os) run s

def X86ImageBound : Prop :=
  ∀ (os : OS) (slide : BitVec 64) (run : X86.Cpu → X86.Cpu → Prop) (s : X86.Cpu),
    X86_64.EntryConditions (x86Profile os) (slide + x86Entry os) s →
    X86CalleeLoaded os slide s →
    (∀ i < x86CalleeImage.size, X86_64.outside
      (slide + x86Callee os + BitVec.ofNat 64 i) (s.regs.rsp.toNat - 96) 96) →
    (∀ c, c.rip = slide + x86Callee os → X86CalleeLoaded os slide c → X86_64.ShaEntry c →
      ∃ t, run c t ∧ X86_64.ShaReturn c t) →
    X86_64.CallerOutcome (x86Profile os) (slide + x86Entry os) run s

open Quic.RISCV64.LinuxRAM in
def RISCV64ImageBound : Prop :=
  ∀ (p : RISCV64.Placement) (slide : BitVec 64) (run : RAMMachine → RAMMachine → Prop) (s : RAMMachine),
    RISCV64.EntryConditions p .linux (slide + riscvEntry) s →
    RISCV64CalleeLoaded p slide s →
    (∀ i < riscvCalleeImage.size,
      ¬ RISCV64.callerWrites p s (p.physical (slide + riscvCallee + BitVec.ofNat 64 i)).toNat) →
    (∀ c, c.regs.get? .PC = some (slide + riscvCallee) → RISCV64CalleeLoaded p slide c → RISCV64.ShaEntry p c →
      ∃ t, run c t ∧ RISCV64.ShaReturn p c t) →
    RISCV64.CallerOutcome p .linux (slide + riscvEntry) run s

def CalleeImageExpected : Prop := Arm64ImageBound ∧ X86ImageBound ∧ RISCV64ImageBound

end Quic.TlsHash.LinkedProfiles
