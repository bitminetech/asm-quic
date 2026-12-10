import Requirements.QuicPut16X86_64Scoped
import Proofs.QuicPut16X86_64

namespace Quic.Put16.X86_64

/-- Intermediate theorem: full equal requirements and artifact binding remain separate. -/
theorem scopedCall : ScopedExpected := by
  intro s base live image ip codeDisjoint stackDisjoint target
  exact fetched_reference s base live image ip codeDisjoint stackDisjoint target

#print axioms scopedCall

end Quic.Put16.X86_64
