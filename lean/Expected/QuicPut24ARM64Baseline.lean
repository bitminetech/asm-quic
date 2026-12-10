import Expected.QuicPut24Contract
import Requirements.QuicPut24ARM64Equal

namespace Quic.Put24.ARM64

open Arm64 Contract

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

def Projected {os : OS} (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  (instructionObservations k.entry s).flatMap (·.getD []) =
    [.fetch k.entry, .read k.input 4, .fetch (k.entry + 4), .fetch (k.entry + 8),
     .write k.output 1, .fetch (k.entry + 12), .fetch (k.entry + 16),
     .write (k.output + 1) 1, .fetch (k.entry + 20), .write (k.output + 2) 1,
     .fetch (k.entry + 24), .fetch (k.entry + 28),
     .returnTo k.continuation]

def requirementsFor (os : OS) : Baseline.Requirements := Contract.requirements
  { image := imageBytes
    loading := LoadPreserved os.profile
    status := StatusGuarantee
    capacity := All os fun load s => (execute load.actualEntry s).readReg64 .x0 ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun load s => (execute load.actualEntry s).readReg64 .x0 ≠ 0 →
      (execute load.actualEntry s).mem = s.mem
    commits := ExactAndEffectFree ∧ StatusGuarantee
    footprint := AccessAndFrame ∧ All os (fun load s => Footprint os.profile (publicKey os load s))
    abi := CallGuarantee ∧ All os (fun load s => (execute load.actualEntry s).pc = load.actualCall + 4)
    execution := EightSteps
    trace := All os (@Projected os) ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ ExactAndEffectFree
    timing := All os fun load s => Projected load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      duration timing env os.profile (publicKey os load s) = duration timing env os.profile (publicKey os load other)
    interaction := InstructionCoverage ∧ ExactAndEffectFree }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Put24.ARM64
