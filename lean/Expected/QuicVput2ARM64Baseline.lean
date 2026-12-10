import Expected.QuicVput2Contract
import Requirements.QuicVput2ARM64Equal

namespace Quic.Vput2.ARM64

open Arm64 Quic.Put24.Contract Contract

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  machine : ScopedEntry load.actualEntry s
  link : s.readReg64 .lr = load.actualCall + 4
  spAligned : s.sp.toNat % 16 = 0
  returnAligned : (load.actualCall + 4).toNat % 4 = 0
  continuationExtent : (Baseline.Region.mk load.actualCall 8).Valid
  executableContinuation : s.mem.canExec (load.actualCall + 4) 4 = true

def publicKey (os : OS) (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.readReg64 .x0, s.readReg64 .x1, s.sp, load.actualCall + 4⟩

def All (os : OS) (P : (load : Load os.profile) → State → Prop) : Prop :=
  ∀ load s, LoadedEntry os load s → P load s

def PriorIndependent : Prop := ∀ b₁ b₂ s₁ s₂, ScopedEntry b₁ s₁ → ScopedEntry b₂ s₂ →
  s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0) →
  resultBytes (execute b₁ s₁) (s₁.readReg64 .x1) = resultBytes (execute b₂ s₂) (s₂.readReg64 .x1)

def Projected {os : OS} (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  (instructionObservations k.entry s).flatMap (·.getD []) =
    [.fetch k.entry, .read k.input 8, .fetch (k.entry + 4), .fetch (k.entry + 8),
     .fetch (k.entry + 12), .write k.output 1, .fetch (k.entry + 16),
     .write (k.output + 1) 1, .fetch (k.entry + 20), .fetch (k.entry + 24),
     .returnTo k.continuation]

def requirementsFor (os : OS) : Baseline.Requirements := Quic.Put24.Contract.requirements
  { image := imageBytes
    loading := LoadPreserved os.profile
    status := StatusGuarantee
    capacity := All os fun load s => (execute load.actualEntry s).readReg64 .x0 ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun load s => (execute load.actualEntry s).readReg64 .x0 ≠ 0 →
      (execute load.actualEntry s).mem = s.mem
    commits := ExactAndEffectFree ∧ StatusGuarantee
    footprint := AccessAndFrame ∧ All os (fun load s => Contract.Footprint os.profile (publicKey os load s))
    abi := CallGuarantee ∧ All os (fun load s => (execute load.actualEntry s).pc = load.actualCall + 4)
    execution := SevenSteps
    trace := All os (@Projected os) ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ ExactAndEffectFree
    timing := All os fun load s => Projected load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      Contract.duration timing env os.profile (publicKey os load s) = Contract.duration timing env os.profile (publicKey os load other)
    interaction := InstructionCoverage ∧ ExactAndEffectFree }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vput2.ARM64
