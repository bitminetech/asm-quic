import Models.AsmCrypto.X86HMACSHA256
import Proofs.AsmCrypto.HMACSHA256.CodeLayout
import Proofs.AsmCrypto.HMACSHA256.LinkedCalls
import Models.AsmCrypto.X86SHA256Decode

namespace Crypto.HMACSHA256.X86_64

open X86

def decodeSite (routine : Routine) (offset : Nat) : Option (Nat × Flow) := do
  let instr ← decodeAt routine offset
  let target (disp : Val) := routine.offset + offset + instr.len + disp.toInt
  let flow ← match instr.op with
    | .jmp (.rel d) => some (.jump (target d))
    | .jcc _ d => some (.branch (target d))
    | .call (.rel d) => some (.call (target d))
    | .ret => some .ret
    | .repstrop .. => some .repeat
    | .mov .. | .lea .. | .push .. | .pop .. | .bin .. | .un .. | .cmov .. => some .next
    | _ => none
  return (instr.len, flow)

theorem entry_layout :
    checkedLayout entry (decodeSite entry) [(0x40, key.offset), (0xf6, finish.offset)] 0x10e =
      true := by decide +kernel

theorem key_layout :
    checkedLayout key (decodeSite key) [(0x3f, sha256Offset)] 0x52 = true := by decide +kernel

theorem finish_layout :
    checkedLayout finish (decodeSite finish) [(0x1c, sha256Offset), (0xaa, sha256Offset)] 0xc0 =
      true := by decide +kernel

end Crypto.HMACSHA256.X86_64
