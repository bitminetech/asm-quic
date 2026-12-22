import Models.AsmCrypto.HKDFSHA256Image
import Proofs.AsmCrypto.HMACSHA256.RISCV64LinkedExecution

namespace Crypto.HKDFSHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

open Crypto.HMACSHA256 (Routine Flow checkedLayout)

namespace RISCV64

open Crypto.HMACSHA256.RISCV64 (decodeSite)

theorem linked_extract :
    checkedLayout extract (decodeSite extract) [(4, Crypto.HMACSHA256.RISCV64.entry.offset)] 0xc = true := by
  decide +kernel

theorem linked_expand :
    checkedLayout expand (decodeSite expand)
      [(0x62, Crypto.HMACSHA256.RISCV64.key.offset), (0x17e, Crypto.HMACSHA256.RISCV64.finish.offset)]
      0x1e8 = true := by
  decide +kernel

end RISCV64

end Crypto.HKDFSHA256
