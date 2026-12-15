import Expected.QuicLookupImages
import Proofs.QuicSlotCall

namespace Quic.Lookup.Linked
open Quic.Put24.Contract (Profile Load)
open Quic.Slot (TableKind)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem registered (p : Profile) (k : TableKind) : Registered p k := by
  unfold Registered
  cases p <;> cases k <;> decide +kernel

end Quic.Lookup.Linked
