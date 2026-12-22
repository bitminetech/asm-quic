import Models.AsmCrypto.HKDFSHA256Image
import Proofs.AsmCrypto.HMACSHA256.X86LinkedExecution

namespace Crypto.HKDFSHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

open Crypto.HMACSHA256 (Routine Flow checkedLayout)

namespace X86_64

open Crypto.HMACSHA256.X86_64 (decodeSite)

theorem linked_extract :
    checkedLayout extract (decodeSite extract) [(4, Crypto.HMACSHA256.X86_64.entry.offset)] 0xd = true := by
  decide +kernel

theorem linked_expand :
    checkedLayout expand (decodeSite expand)
      [(0x69, Crypto.HMACSHA256.X86_64.key.offset), (0x194, Crypto.HMACSHA256.X86_64.finish.offset)]
      0x1de = true := by
  decide +kernel

end X86_64

end Crypto.HKDFSHA256
