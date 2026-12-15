import Proofs.QuicDerSigGetRISCV64Footprint

namespace Quic.DerSigGet.RISCV64

theorem sealedIntegerRegistration : RegisteredInteger := ⟨by decide, by decide, by decide⟩

theorem linux_equal : LinuxExpected := completed sealedIntegerRegistration

end Quic.DerSigGet.RISCV64
