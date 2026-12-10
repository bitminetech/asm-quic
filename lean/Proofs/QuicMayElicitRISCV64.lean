import Proofs.QuicMayElicitLinked
import Proofs.QuicRingFreeRVBaseline

namespace Quic.MayElicit.RISCV64

open Quic.RingFree.RISCV64

theorem linux_recovery_and_dataflow : ExpectedLinked registered riscvGate :=
  compose _ linux_equal _ riscv_dataflow

#print axioms linux_recovery_and_dataflow

end Quic.MayElicit.RISCV64
