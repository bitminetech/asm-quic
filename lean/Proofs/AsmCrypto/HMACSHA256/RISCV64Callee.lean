import Proofs.AsmCrypto.HMACSHA256.Reference
import Proofs.AsmCrypto.RISCV64.CallResults

namespace Crypto.HMACSHA256

open Crypto.Reference
open CryptoEth.Cryptography.Hash

theorem RISCV64.sha256_callee (base : Crypto.RISCV64.Addr) (state : Crypto.RISCV64.CPU)
    (input : ByteList) (extent : Nat) (entry : Crypto.RISCV64.CallerEntry base state input extent) :
    ∃ out,
      Crypto.RISCV64.runUntilReturn base state (Crypto.RISCV64.callSteps input.bytes.size) = some out ∧
      Crypto.RISCV64.CallResult state out input ∧ Crypto.RISCV64.FrameResult state out ∧
      Crypto.ARM64.Imported.memoryBytes32 out.mem (state.reg 11) =
        (Sha256.hash32 input.bytes).map UInt8.toBitVec := by
  obtain ⟨out, executed, result, frame⟩ := Crypto.RISCV64.caller_result base state input extent entry
  refine ⟨out, executed, result, frame, ?_⟩
  rw [result.digest, sha256_digest_eq_ethlib input entry.length]

end Crypto.HMACSHA256
