import Expected.QuicCidPutARM64Linked
import Proofs.QuicCidPutRoster
import Proofs.QuicCidPutARM64

noncomputable section
namespace Quic.CidPut.Linked

theorem armImages :
    (receipt .linuxArm).image = ARM64.image ∧
    (receipt .windowsArm).image = ARM64.image ∧
    (receipt .macosArm).image = ARM64.image := by decide +kernel

theorem linux_arm_equal : LinuxArmExpected := loadedEqual ARM64.linux_equal
theorem windows_arm_equal : WindowsArmExpected := loadedEqual ARM64.windows_equal
theorem macos_arm_equal : MacosArmExpected := loadedEqual ARM64.macos_equal

end Quic.CidPut.Linked
