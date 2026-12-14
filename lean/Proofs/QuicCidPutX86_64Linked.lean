import Expected.QuicCidPutX86_64Linked
import Proofs.QuicCidPutRoster
import Proofs.QuicCidPutX86_64

noncomputable section
namespace Quic.CidPut.Linked

theorem x86Images :
    (receipt .linuxX86).image = X86_64.image ∧
    (receipt .windowsX86).image = X86_64.image ∧
    (receipt .macosX86).image = X86_64.image := by decide +kernel

theorem linux_x86_equal : LinuxX86Expected := loadedEqual X86_64.linux_equal
theorem windows_x86_equal : WindowsX86Expected := loadedEqual X86_64.windows_equal
theorem macos_x86_equal : MacosX86Expected := loadedEqual X86_64.macos_equal

end Quic.CidPut.Linked
