import Expected.QuicTPReadCopy
import Expected.QuicTPReadARM64Platform

namespace Quic.TPRead.ARM64
open Quic.TPRead.Registered

/-- This image stages both token words inline. No copy call is present. -/
def copyChildren {os : OS} (_a : Invocation os) : Children Arm64.State :=
  copies (fun _ _ => False) (fun _ _ _ => False)

end Quic.TPRead.ARM64
