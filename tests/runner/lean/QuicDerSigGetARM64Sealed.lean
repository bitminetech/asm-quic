import Proofs.QuicDerSigGetARM64Footprint

namespace Quic.DerSigGet.ARM64

theorem sealedIntegerRegistration (os : OS) : RegisteredInteger os := by
  cases os <;> exact ⟨by decide, by decide, by decide⟩

theorem linuxEqual : LinuxExpected := completed (sealedIntegerRegistration .linux)
theorem macosEqual : MacosExpected := completed (sealedIntegerRegistration .macos)
theorem windowsEqual : WindowsExpected := completed (sealedIntegerRegistration .windows)

end Quic.DerSigGet.ARM64
