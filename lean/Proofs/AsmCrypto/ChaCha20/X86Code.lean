import Models.AsmCrypto.AES128CTRX86
import Models.AsmCrypto.ChaCha20Image
import Proofs.AsmCrypto.Keccak256.X86Code

namespace Crypto.ChaCha20.X86_64

open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields)

def blockCode : Option (List (Nat × Instr)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Instr.len blockSize 0 blockInstructions

def xorCode : Option (List (Nat × Instr)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Instr.len xorSize 0 xorInstructions

private def blockFlow (offset : Nat) (i : Instr) : Option Flow :=
  match i.op with
  | .vload .. | .vstore .. | .vmovg .. | .vmovgld .. | .vmov .. |
    .vbin .. | .vshifti .. | .vshiftdq .. | .vshuf .. | .movx .. => some .next
  | _ => Crypto.Keccak256.X86_64.instructionFlow offset i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem block_layout : Crypto.Keccak256.leafLayout blockCode blockFlow 0x17e = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem xor_layout :
    let routine : Routine := ⟨xorOffset, xorInstructions.foldl (· ++ ·) #[]⟩
    checkedLayout routine (fun offset => do
      let i ← Crypto.Keccak256.instructionAt xorCode offset
      let target (d : Val) := routine.offset + offset + i.len + d.toInt
      let flow ← match i.op with
        | .call (.rel d) => some (.call (target d))
        | _ => blockFlow (xorOffset + offset) i
      return (i.len, flow)) [(0x31, blockOffset)] 0x8b = true :=
  by decide +kernel

end Crypto.ChaCha20.X86_64
