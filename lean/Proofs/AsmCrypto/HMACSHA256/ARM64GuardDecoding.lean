import Proofs.AsmCrypto.HMACSHA256.ARM64Code

namespace Crypto.HMACSHA256

theorem ARM64.guard_decoded :
    ARM64.decodeAt ARM64.entry 0x38 = some (.addSubImm .W64 .SUBS .x4 .x4 96 false) ∧
    ARM64.decodeAt ARM64.entry 0x3c = some (.bCond .CC 0xd8) ∧
    ARM64.decodeAt ARM64.entry 0x40 = some (.addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0) ∧
    ARM64.decodeAt ARM64.entry 0x44 = some (.bCond .CC 0xd0) := by
  decide +kernel

end Crypto.HMACSHA256
