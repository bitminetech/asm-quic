import Proofs.QuicMayElicitLinked
import Proofs.QuicRingFreeARM64Baseline

namespace Quic.MayElicit.ARM64

open Quic.RingFree.ARM64

theorem linux_recovery_and_dataflow : ExpectedLinked (registered .linux) armGate :=
  compose _ linux_equal _ arm_dataflow

theorem windows_recovery_and_dataflow : ExpectedLinked (registered .windows) armGate :=
  compose _ windows_equal _ arm_dataflow

theorem macos_recovery_and_dataflow : ExpectedLinked (registered .macos) armGate :=
  compose _ macos_equal _ arm_dataflow

#print axioms linux_recovery_and_dataflow
#print axioms windows_recovery_and_dataflow
#print axioms macos_recovery_and_dataflow

end Quic.MayElicit.ARM64
