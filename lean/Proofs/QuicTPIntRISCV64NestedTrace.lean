import Expected.QuicTPIntRISCV64NestedTrace
import Proofs.QuicVlenRISCV64
import Proofs.QuicVputRISCV64

namespace Quic.TPInt.RISCV64

theorem nested_trace_equal : NestedTraceExpected := by
  intro s t base p q a b hPublic
  refine ⟨Quic.Vlen.RISCV64.equal.publicControlAndAddresses p.width q.width
    a.widthPlace.entry b.widthPlace.entry hPublic.width,?_⟩
  intro i
  obtain ⟨_,left⟩ := a.stages i
  obtain ⟨_,right⟩ := b.stages i
  exact Quic.Vput.RISCV64.equal.publicControlAndAddresses (p.stage i).leaf (q.stage i).leaf
    left.leaf.entry right.leaf.entry (hPublic.writer i)

end Quic.TPInt.RISCV64
