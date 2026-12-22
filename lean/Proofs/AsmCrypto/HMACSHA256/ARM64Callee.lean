import Proofs.AsmCrypto.HMACSHA256.Reference
import Proofs.AsmCrypto.ARM64.NativeEqual

namespace Crypto.HMACSHA256

open Crypto.Reference
open CryptoEth.Cryptography.Hash

theorem ARM64.sha256_callee (base : BitVec 64) (state : Arm64.State) (input : ByteList)
    (extent : Nat) (authority : Crypto.Baseline.Authority) (fpcr : BitVec 32)
    (entry : Crypto.ARM64.Imported.PermissionViewInputs base state input extent authority) :
    ∃ out observations,
      Crypto.ARM64.Imported.SerialCallResult base state input extent authority fpcr out observations ∧
      Crypto.ARM64.Imported.memoryBytes32 out.mem (state.readReg64 .x1) =
        (Sha256.hash32 input.bytes).map UInt8.toBitVec := by
  have serial : Crypto.ARM64.NativeRequirements.Serial :=
    Crypto.ARM64.sha256.equal.referenceAndSafety.2
  obtain ⟨out, observations, result⟩ := serial base state input extent authority fpcr entry
  refine ⟨out, observations, result, ?_⟩
  rw [result.safe.digest, sha256_digest_eq_ethlib input entry.length]

end Crypto.HMACSHA256
