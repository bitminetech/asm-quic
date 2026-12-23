import Models.AsmCrypto.AES128CTRX86
import Models.AsmCrypto.Poly1305Image
import Proofs.AsmCrypto.ChaCha20.X86Code
import Proofs.AsmCrypto.Poly1305.Layout

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.HMACSHA256 (Flow)

def decoded (bytes : List (Array UInt8)) : Option (List (Nat × Instr)) :=
  decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes

def flow (offset : Nat) (i : Instr) : Option Flow :=
  match i.op with
  | .call (.rel d) => some (.call ((offset : Int) + i.len + d.toInt))
  | .movx .. | .cmov .. | .imulr .. | .muldiv .mul .. | .shift .. => some .next
  | _ => Crypto.Keccak256.X86_64.instructionFlow offset i

private def layout := linkedLayout decodeChunk Instr.len flow

def chachaBlockOffset : Nat := 0x300
def chachaXorOffset : Nat := chachaBlockOffset + Crypto.ChaCha20.X86_64.xorOffset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem helper_layouts :
    layout initOffset initInstructions [] (initSize - 1) = true ∧
    layout blocksOffset blocksInstructions [] (blocksSize - 1) = true ∧
    layout emitOffset emitInstructions [] (emitSize - 1) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem mac_layout :
    layout macOffset macInstructions [(0x25, initOffset), (0x4a, blocksOffset), (0xac, blocksOffset), (0xb7, emitOffset)]
      (macSize - 1) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem aead_layouts :
    layout encryptOffset encryptInstructions
      [(0x4c, chachaBlockOffset), (0x5a, initOffset), (0x79, chachaXorOffset), (0xab, blocksOffset), (0xd1, blocksOffset), (0x10f, blocksOffset), (0x121, emitOffset)]
      (encryptSize - 1) = true ∧
    layout decryptOffset decryptInstructions
      [(0x5b, chachaBlockOffset), (0x69, initOffset), (0x9f, blocksOffset), (0xc5, blocksOffset), (0x103, blocksOffset), (0x115, emitOffset), (0x160, chachaXorOffset)]
      (decryptSize - 1) = true := by decide +kernel

end Crypto.Poly1305.X86_64
