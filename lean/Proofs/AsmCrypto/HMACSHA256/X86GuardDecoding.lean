import Proofs.AsmCrypto.HMACSHA256.X86Code

namespace Crypto.HMACSHA256

theorem X86_64.guard_decoded :
    X86_64.decodeAt X86_64.entry 0x27 = some ⟨.bin .sub .q (.reg .rcx) (.imm 96), 4⟩ ∧
    X86_64.decodeAt X86_64.entry 0x2b = some ⟨.jcc .b 0xcf, 6⟩ ∧
    X86_64.decodeAt X86_64.entry 0x31 = some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ ∧
    X86_64.decodeAt X86_64.entry 0x34 = some ⟨.jcc .b 0xc6, 6⟩ := by
  decide +kernel

end Crypto.HMACSHA256
