import Expected.QuicRingTidyScope
import Expected.QuicRingTidyARM64Bytes
import Expected.QuicRingTidyARM64Lease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline Quic.Put24.Contract

inductive ArmOS where | linux | windows | macos
def ArmOS.profile : ArmOS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

/-- Only ordinary private-state load/store, integer and leaf control
instructions. Fetch/decode and loaded code identity are separately checked. -/
def ordinaryArm : Arm64.Instr → Bool
  | .ldr .. | .str .. | .cbz .. | .bitfield .. | .addSubShift .. | .logicalImm ..
  | .bCond .. | .addSubImm .. | .condSelect .. | .b .. | .moveWide .. => true
  | .ret (.gpr i) => i == 30
  | _ => false

def ArmTiming : Prop :=
  ∀ (base : ARM64.Word) (a b : Arm64.State) (retire : Nat) (cost : ARM64.TraceEvent → Nat),
    ARM64.ExecutionEntry base a → ARM64.ExecutionEntry base b → ARM64.PublicEqual a b →
    ∃ es fs t u, ARM64.Fetched (ARM64.program base) es a t ∧ ARM64.Fetched (ARM64.program base) fs b u ∧
      t.pc = ARM64.reg a 30 ∧ u.pc = ARM64.reg b 30 ∧ Duration retire cost es = Duration retire cost fs

def arm (os : ArmOS) : Scope where
  image := (ARM64.words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  statusAndReturn := ARM64.LinkedExecutionExpected os.profile
  output := ARM64.ByteCorrespondenceExpected
  bounds := ARM64.ObservedDataLeaseExpected
  observations := ARM64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure ∧ ARM64.TraceScratchExpected
  timing := ArmTiming
  noExternalEffects := ARM64.DecodeExpected ∧ ARM64.instructions.all ordinaryArm = true

def LinuxArm64Expected : Prop := Equal (requirements (arm .linux))
def WindowsArm64Expected : Prop := Equal (requirements (arm .windows))
def MacosArm64Expected : Prop := Equal (requirements (arm .macos))

end Quic.RingTidy.Registered
