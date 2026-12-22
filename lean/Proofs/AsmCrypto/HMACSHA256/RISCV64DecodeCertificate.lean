import Models.AsmCrypto.RISCV64SailDecodeHMAC
import Models.AsmCrypto.RISCV64SailDecodeProof
import Proofs.AsmCrypto.HMACSHA256.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

def HMACImageDecodeAt (routine : Crypto.HMACSHA256.Routine)
    (s : RegisterMachine) (off : Nat) : Prop :=
  ∃ (bytes : Nat) (ast : instruction) (legacy : Crypto.HMACSHA256.RISCV64.Op),
    decodeResult s (fun idx => routine.image[idx]!.toBitVec) off routine.image.size =
      some (bytes, .ok ast s) ∧
    hmacInstruction (bytes, ast) = some legacy ∧
    Crypto.HMACSHA256.RISCV64.decodeAtBound routine off routine.image.size = some legacy

end Crypto.RISCV64.SailPort
