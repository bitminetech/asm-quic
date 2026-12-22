import Expected.QuicDetectLossPublic
import Expected.QuicOnAckAfterDetector

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring stateBytes)
def DetectorAgrees (p : Profile) (b : Buffers) (r : Ring) (x y : DetectLoss.Expected.Input)
    (m u : Bytes) : Prop :=
  ∀ {t t' : Bytes} {c c' : DetectLoss.Registered.Buffers}
    {i : DetectLoss.Registered.Input t c} {j : DetectLoss.Registered.Input t' c'},
    c = detectBuffers p b → i.c = b.conn → i.x = x → i.ring = r →
    RecordGone.Same b.extent (stateBytes t c) (arenaBytes b m) →
    c' = detectBuffers p b → j.c = b.conn → j.x = y → j.ring = r →
    RecordGone.Same b.extent (stateBytes t' c') (arenaBytes b u) →
    DetectLoss.Registered.Agrees p i j

end Quic.OnAck.Registered
