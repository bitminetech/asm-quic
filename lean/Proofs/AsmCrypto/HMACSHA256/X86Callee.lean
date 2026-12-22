import Proofs.AsmCrypto.HMACSHA256.Reference
import Proofs.AsmCrypto.X86_64.NativeEqual

namespace Crypto.HMACSHA256

open Crypto.Reference
open CryptoEth.Cryptography.Hash

theorem X86_64.sha256_callee {base : X86.Val} {state : X86.Cpu} {input : ByteList}
    {extent : Nat} {authority : Crypto.Baseline.Authority}
    (entry : Crypto.X86_64.PermissionEntry base state input extent authority) :
    ∃ out events,
      Crypto.X86_64.NativeSerial base state out input extent authority events ∧
      Crypto.ARM64.Imported.memoryBytes32 (Crypto.X86_64.byteView out.mem) (state.regs.get .rsi) =
        (Sha256.hash32 input.bytes).map UInt8.toBitVec := by
  have serial : Crypto.X86_64.NativeRequirements.Serial :=
    Crypto.X86_64.sha256.equal.referenceAndSafety.2
  obtain ⟨out, events, result⟩ := serial base state input extent authority entry
  refine ⟨out, events, result, ?_⟩
  rw [result.result.digest, sha256_digest_eq_ethlib input entry.bound]

end Crypto.HMACSHA256
