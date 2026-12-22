import Expected.QuicHkdfExtractARM64Trace
import Proofs.QuicHkdfExtractARM64Serial

namespace Quic.HkdfExtract.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.HMACSHA256.ARM64

theorem path {base : BitVec 64} {s t : State} {trace : List InstructionObservation}
    (run : NativeExecution base s trace t) : Run base s trace t := by
  induction run with
  | nil s ok => exact .nil s ok
  | @cons p i s out rest image allowed live fetch tail ih =>
    have body : Image base p := by
      cases image with
      | hash => exact .hash
      | localBody member => exact .body member
    exact .step body live (fetchMem_some_canExec _ _ _ _ fetch) fetch
      (hmac_data_allowed i s allowed tail.running) ih

end Quic.HkdfExtract.ARM64
