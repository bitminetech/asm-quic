import Expected.QuicOnAckFrameKeep

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.RecordGone (Same)
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

structure FrameRights (b : Buffers) (r : Ring) (i : Nat) (before : Bytes)
    extends FrameSupply b (r.slot i) before where
  loan : ∀ {m arg j freed u f} (eq : Same b.extent m (arenaBytes b before))
    (req : RecordGone.request arg = ⟨b.conn,r.slot i,true⟩)
    (prev : RecordGone.Progress b.extent m arg j freed u)
    (idx : (RecordGone.frameCalls m ⟨b.conn,r.slot i,true⟩)[j]? = some f)
    (c : RecordGone.Registered.Buffers) (st : c.state = b.arena) (sz : c.extent = b.extent),
    References (frame eq req prev idx c st sz) r

variable {b : Buffers} {r : Ring} {i n : Nat} {m initial arg u : Bytes} {freed : List Nat}

end Quic.OnAck.Registered
