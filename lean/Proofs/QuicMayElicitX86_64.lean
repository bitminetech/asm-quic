import Proofs.QuicMayElicitLinked
import Proofs.QuicRingFreeX86Baseline

namespace Quic.MayElicit.X86_64

open Quic.RingFree.X86_64

theorem linux_recovery_and_dataflow : ExpectedLinked (registered .linux) x86Gate :=
  compose _ linux_equal _ x86_dataflow

theorem windows_recovery_and_dataflow : ExpectedLinked (registered .windows) x86Gate :=
  compose _ windows_equal _ x86_dataflow

theorem macos_recovery_and_dataflow : ExpectedLinked (registered .macos) x86Gate :=
  compose _ macos_equal _ x86_dataflow

#print axioms linux_recovery_and_dataflow
#print axioms windows_recovery_and_dataflow
#print axioms macos_recovery_and_dataflow

end Quic.MayElicit.X86_64
