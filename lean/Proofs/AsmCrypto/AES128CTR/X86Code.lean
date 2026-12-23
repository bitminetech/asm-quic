import Models.AsmCrypto.AES128CTRX86
import Models.AsmCrypto.AES128CTRImage
import Proofs.AsmCrypto.AES128CTR.Layout
import Proofs.AsmCrypto.Poly1305.X86Code

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.HMACSHA256 (Flow)
open Crypto.X86_64 (ByteReader byte fields immediate)

def flow (offset : Nat) (instruction : Instr) : Option Flow :=
  match instruction.op with
  | .jcc _ displacement => some (.branch ((offset : Int) + instruction.len + displacement.toInt))
  | .setcc .. | .bswap .. => some .next
  | _ => Crypto.Poly1305.X86_64.flow offset instruction

private def layout := checkedRoutine decodeChunk Instr.len flow

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_layout :
    layout ctrOffset ctrInstructions [(0x3c, expandOffset), (0x65, ctrXorOffset)] (ctrSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem expand_layout :
    layout expandOffset expandInstructions
      [(0xbc, bitsliceOffset), (0xc9, sboxOffset), (0xdb, bitsliceOffset), (0x147, bitsliceOffset)]
      (expandSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_xor_layout :
    layout ctrXorOffset ctrXorInstructions [(0x7d, encrypt4Offset)] (ctrXorSize - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem encrypt4_layout :
    layout encrypt4Offset encrypt4Instructions
      [(0x19, bitsliceOffset), (0x39, sboxOffset), (0x54, mixOffset), (0x6a, bitsliceOffset)]
      (encrypt4Size - 1) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 28000000 in
theorem helper_layouts :
    layout bitsliceOffset bitsliceInstructions [] (bitsliceSize - 1) = true ∧
    layout sboxOffset sboxInstructions [] (sboxSize - 1) = true ∧
    layout mixOffset mixInstructions [] (mixSize - 1) = true := by
  decide +kernel

end Crypto.AES128CTR.X86_64
