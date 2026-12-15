import Expected.QuicOnStreamResetImages
import Reference.QuicOnStreamReset

namespace Quic.OnStreamReset
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem Linked.registered (p : Profile) : Linked.Registered p := by
  refine ⟨?_,?_,?_,?_⟩
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · cases p <;> exact .tail _ (.tail _ (.head _))
  · cases p <;> decide +kernel

end Quic.OnStreamReset
