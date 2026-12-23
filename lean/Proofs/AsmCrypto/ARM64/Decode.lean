import Models.AsmCrypto.AES128CTRARM64
import Models.AsmCrypto.ARM64

namespace Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
/-- A closed computation in Lean's kernel over the unchanged imported decoder.
This establishes vocabulary coverage, not termination or functional correctness. -/
theorem all_instructions_decode :
    ((imageWords.toList.take 151).all fun word => (Arm64.decode word).isSome) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem all_instructions_permitted :
    ((imageWords.toList.take 151).all fun word =>
      ((Arm64.decode word).map permittedInstruction).getD false) = true := by
  decide +kernel

end Crypto.ARM64.Imported
