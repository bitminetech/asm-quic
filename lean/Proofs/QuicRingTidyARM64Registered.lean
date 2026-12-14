import Proofs.QuicRingTidyScope
import Expected.QuicRingTidyARM64Registered
import Proofs.QuicRingTidyARM64Bytes
import Proofs.QuicRingTidyARM64Lease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline

private theorem armTiming : ArmTiming := by
  intro base left right retire cost a b eq
  obtain ⟨ev, t, u, leftSteps, rightSteps, leftPC, rightPC, _⟩ :=
    ARM64.trace_noninterference base left right a b eq
  exact ⟨ev, ev, t, u, leftSteps, rightSteps, leftPC, rightPC, rfl⟩

private theorem armEqual (os : ArmOS) (linked : ARM64.LinkedExecutionExpected os.profile) :
    Equal (requirements (arm os)) :=
  assemble (arm os) linked ARM64.byte_correspondence ARM64.observed_data_lease
    ARM64.trace_noninterference ⟨portable_disclosure, ARM64.trace_scratch⟩ armTiming
    ⟨ARM64.decode_image, by decide +kernel⟩

theorem linuxArm64_equal : LinuxArm64Expected := armEqual .linux ARM64.linux_execution
theorem windowsArm64_equal : WindowsArm64Expected := armEqual .windows ARM64.windows_execution
theorem macosArm64_equal : MacosArm64Expected := armEqual .macos ARM64.macos_execution

end Quic.RingTidy.Registered
