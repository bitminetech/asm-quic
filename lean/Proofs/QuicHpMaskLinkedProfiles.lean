import Expected.QuicHpMaskLinkedProfiles
import Proofs.QuicHpMaskX86_64Wrapper
import Proofs.QuicHpMaskARM64Wrapper
import Proofs.QuicHpMaskRISCV64Wrapper

namespace Quic.HpMask

theorem X86_64.equal : X86_64.EqualExpected := X86_64.x86_wrapper
theorem ARM64.equal : ARM64.EqualExpected := ARM64.arm64_wrapper
theorem RISCV64.equal : RISCV64.EqualExpected := RISCV64.wrapper

theorem linked_equal : AllLinkedEqualExpected := by
  intro profile
  cases profile
  · exact X86_64.equal
  · exact ARM64.equal
  · exact RISCV64.equal
  · exact X86_64.equal
  · exact ARM64.equal
  · exact X86_64.equal
  · exact ARM64.equal

end Quic.HpMask
