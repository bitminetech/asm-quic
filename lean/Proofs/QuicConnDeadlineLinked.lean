import Expected.QuicConnDeadlineImages
import Reference.QuicConnDeadline

namespace Quic.ConnDeadline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem Linked.registered (p : Profile) : Linked.Registered p := by
  refine ⟨?_,?_⟩
  · cases p <;> decide +kernel
  · intro j
    refine ⟨?_,?_,?_⟩
    · revert j
      cases p <;> decide +kernel
    · have h : (WakeAt.Registered.incoming p)[j.val+1]? = some (Linked.site p j) := by
        unfold Linked.site
        have hlen : (WakeAt.Registered.incoming p).length = 9 := by cases p <;> rfl
        rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
        rfl
      exact List.mem_of_getElem? h
    · revert j
      cases p <;> decide +kernel

end Quic.ConnDeadline
