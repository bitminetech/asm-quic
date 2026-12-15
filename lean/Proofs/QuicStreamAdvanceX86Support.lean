import Proofs.QuicStreamAdvanceX86Nested

namespace Quic.StreamAdvance.X86_64
open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.Put24.Contract (Load)

theorem canonical_remove {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    canonical ((buffers a).entry + 656) = true := by
  have eq : (buffers a).rangesPC os.profile = (buffers a).entry + 656 := by
    cases os <;> rfl
  rw [← eq]
  simpa using (entry.removeExecutable _ (address_inside _ entry.geometry.removeValid (off := 0)
    (by cases os <;> decide))).2

end Quic.StreamAdvance.X86_64
