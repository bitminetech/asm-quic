import Proofs.AsmCrypto.HMACSHA256.RISCV64Code

namespace Crypto.HMACSHA256

theorem RISCV64.guard_decoded :
    RISCV64.decodeAt RISCV64.entry 0x2e = some (.scalar ⟨.addi 7 0 96, 4⟩) ∧
    RISCV64.decodeAt RISCV64.entry 0x32 = some (.scalar ⟨.branch .ltu 5 7 0xe0, 4⟩) ∧
    RISCV64.decodeAt RISCV64.entry 0x36 = some (.sub 5#5 5#5 7#5) ∧
    RISCV64.decodeAt RISCV64.entry 0x3a = some (.scalar ⟨.branch .ltu 5 6 0xd8, 4⟩) := by
  decide +kernel

end Crypto.HMACSHA256
