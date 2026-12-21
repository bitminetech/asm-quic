import Proofs.QuicOnAckARM64Recover

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


variable {a' : Invocation os} {es fs : Trace} {f g : Address} {u' w' : Bytes}
  {x' : DetectLoss.Expected.Input}

theorem RecoveryShown.equal (eq : a.b = a'.b) (lt : ring.head < ring.capacity)
    (detect : DetectorAgrees os.profile a.b ring x x' u u')
    (agree : RecoveryAgrees a.b ring count f g w w')
    (left : RecoveryShown a x ring count f u w es)
    (right : RecoveryShown a' x' ring count g u' w' fs) : es = fs := by
  obtain ⟨d,c,shown,seen,rfl⟩ := left
  obtain ⟨d',c',shown',seen',rfl⟩ := right
  rw [← eq] at shown'
  have first := shown.equal shown' detect
  have same : ∀ j, 0 ≤ j → j < 0+count → growthKey a.b ring f w j = growthKey a'.b ring g w' j := by
    intro j _ bound
    rw [← eq]
    exact agree.growth _ (by omega)
  have second := Grown.equal eq same seen seen'
  have third : tidyTrace a.b ring count (growthPrefix a.b f ring w count) os.profile =
      tidyTrace a.b ring count (growthPrefix a.b g ring w' count) os.profile := by
    unfold tidyTrace
    dsimp only
    rw [tidyScanEq _ _ _ _ _ _ _ lt agree.live]
  rw [first,second,← eq,third,agree.peer]
  simp only [detectionTrace,detectRoute,cleanupLog,validationLog,checkHandshakeLog,spaceRoute,eq]

theorem rearmEqual (eq : a.b = a'.b) (agree : TimerAgrees a.b u u') {log log' : TimerEvents}
    (left : TimerEventsFor a u log) (right : TimerEventsFor a' u' log') :
    rearmLog a log = rearmLog a' log' := by
  rw [TimerEventsFor.unique left right eq agree]
  unfold rearmLog
  rw [eq]

end Quic.OnAck.ARM64
