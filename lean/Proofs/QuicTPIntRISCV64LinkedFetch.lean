import Expected.QuicTPIntRISCV64LinkedFetch
import Proofs.QuicTPIntRISCV64Fetch
import Proofs.QuicTPIntLinked

namespace Quic.TPInt.RISCV64

theorem linked_fetch_equal : LinkedFetchExpected := by
  refine ⟨partition_equal,decode_equal,fetch_equal,rfl,rfl,rfl,?_,?_,rfl,rfl,
    (Linked.binding_equal .linuxRV).2.2.2⟩
  · decide +kernel
  · decide +kernel

end Quic.TPInt.RISCV64
