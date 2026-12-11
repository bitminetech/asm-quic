import Expected.QuicTPIntRISCV64Linked
import Proofs.QuicTPIntRISCV64Call
import Proofs.QuicTPIntRISCV64LinkedFetch

noncomputable section
namespace Quic.TPInt.RISCV64

theorem linux_equal : LinuxLinkedExpected := by
  refine ⟨linked_fetch_equal,call_equal _,?_⟩
  decide +kernel

end Quic.TPInt.RISCV64
