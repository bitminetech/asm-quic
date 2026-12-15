import Expected.QuicStreamCloseImages
import Reference.QuicStreamClose

namespace Quic.StreamClose
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem Linked.registered (p : Profile) : Linked.Registered p := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> decide +kernel
  · cases p <;> exact .tail _ (.head _)
  · cases p <;> decide +kernel

theorem marked (flags : Slot.Word) :
    (mark flags &&& 16) = 16 ∧ (mark flags &&& ~~~16) = (flags &&& ~~~16) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [mark,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true] <;>
    cases (flags.getLsbD i) <;> cases ((16#64).getLsbD i) <;> rfl

end Quic.StreamClose
