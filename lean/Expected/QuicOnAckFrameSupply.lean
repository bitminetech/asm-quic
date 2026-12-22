import Expected.QuicOnAckGoneEntry

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
/-- The frame list is interpreted after the accounting stores and each
    preceding frame action. Its permissions only depend on portable data
    inside the arena. The child can use any disjoint request placement. -/
structure FrameSupply (b : Buffers) (off : Nat) (before : Bytes) where
  frame : ∀ {m arg j freed u f}, RecordGone.Same b.extent m (arenaBytes b before) →
    RecordGone.request arg = ⟨b.conn,off,true⟩ →
    RecordGone.Progress b.extent m arg j freed u →
    (RecordGone.frameCalls m ⟨b.conn,off,true⟩)[j]? = some f →
    ∀ c : RecordGone.Registered.Buffers, c.state = b.arena → c.extent = b.extent →
      RecordGone.Registered.FrameData c u f
  resident : ∀ {m arg j freed u f} (eq : RecordGone.Same b.extent m (arenaBytes b before))
    (req : RecordGone.request arg = ⟨b.conn,off,true⟩)
    (prev : RecordGone.Progress b.extent m arg j freed u)
    (idx : (RecordGone.frameCalls m ⟨b.conn,off,true⟩)[j]? = some f)
    (c : RecordGone.Registered.Buffers) (st : c.state = b.arena) (sz : c.extent = b.extent),
    (frame eq req prev idx c st sz).layout.heapOffset ≤ off

end Quic.OnAck.Registered
