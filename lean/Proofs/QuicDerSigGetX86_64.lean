import Proofs.QuicDerSigGetX86_64Footprint

namespace Quic.DerSigGet.X86_64

theorem sealedIntegerRegistration (os : OS) : RegisteredInteger os := by
  cases os <;> exact ⟨by decide, by decide, by decide⟩

theorem linux_equal : LinuxExpected := completed (sealedIntegerRegistration .linux)
theorem macos_equal : MacosExpected := completed (sealedIntegerRegistration .macos)
theorem windows_equal : WindowsExpected := completed (sealedIntegerRegistration .windows)

end Quic.DerSigGet.X86_64
