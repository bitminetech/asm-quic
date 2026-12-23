import Models.AsmCrypto.AES128CTRX86
import Proofs.AsmCrypto.Keccak256.Code
import Proofs.AsmCrypto.HMACSHA256.X86Code

namespace Crypto.Keccak256.X86_64

open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields immediate)

def decoded : Option (List (Nat × Instr)) := decodeSequence decodeChunk Instr.len codeBytes 0 instructions

def decodeAt := instructionAt decoded

def instructionFlow (offset : Nat) (instr : Instr) : Option Flow := do
  let target (disp : Val) := (offset : Int) + instr.len + disp.toInt
  match instr.op with
    | .jmp (.rel d) => some (.jump (target d))
    | .jcc _ d => some (.branch (target d))
    | .ret => some .ret
    | .repstrop .. => some .repeat
    | .mov .. | .lea .. | .push .. | .pop .. | .bin .. | .un .. | .rot .. => some .next
    | _ => none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem layout : leafLayout decoded instructionFlow 0x6ff = true := by decide +kernel

end Crypto.Keccak256.X86_64
