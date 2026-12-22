import Expected.QuicHeapAllocRegion
import Expected.QuicStreamFreeExecution

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
variable {r : Region} {v : Address} {n : Nat}

theorem subvalid (valid : r.Valid) (fit : inside r v n) :
    (Region.mk v n).Valid := Nat.le_trans fit.2 valid

theorem submem (fit : inside r v n) {x : Address} (hit : (Region.mk v n).Contains x) :
    r.Contains x := by
  unfold inside at fit
  unfold Region.Contains at *
  dsimp only at hit
  omega

theorem subinside (fit : inside r v n) {x : Address} {w : Nat}
    (hit : inside (Region.mk v n) x w) : inside r x w := by
  unfold inside at *
  dsimp only at hit
  omega

end Quic.StreamFree.Registered
