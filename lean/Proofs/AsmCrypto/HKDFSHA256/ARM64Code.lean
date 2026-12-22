import Models.AsmCrypto.HKDFSHA256Image
import Proofs.AsmCrypto.HMACSHA256.ARM64LinkedExecution

namespace Crypto.HKDFSHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

open Crypto.HMACSHA256 (Routine Flow checkedLayout)

namespace ARM64

open Crypto.HMACSHA256.ARM64 (decodeAt)

def decodeSite (routine : Routine) (offset : Nat) : Option (Nat × Flow) :=
  match decodeAt routine offset with
  | some (.condSelect ..) => some (4, .next)
  | _ => Crypto.HMACSHA256.ARM64.decodeSite routine offset

theorem linked_extract :
    checkedLayout extract (decodeSite extract) [(8, Crypto.HMACSHA256.ARM64.entry.offset)] 0x10 = true := by
  decide +kernel

theorem linked_expand :
    checkedLayout expand (decodeSite expand)
      [(0x78, Crypto.HMACSHA256.ARM64.key.offset), (0x18c, Crypto.HMACSHA256.ARM64.finish.offset)]
      0x1fc = true := by
  decide +kernel

end ARM64

end Crypto.HKDFSHA256
