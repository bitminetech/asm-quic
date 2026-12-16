import Expected.QuicStreamAckedARM64Service



namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

/-- The actual nested execution, including range removal and heap release. -/
structure MoveRun (a : Invocation os) (eng : Engines d (buffers a))
    (b : Bool) (s : State)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s))
    (es : List Event) (t : State) : Prop where
  layout : moveArgs a eng b s = moveLayout (buffers a) os.profile b
  entry : StreamAdvance.ARM64.Ready (d.load (moveSite b)) (mover a eng b s i)
  run : StreamAdvance.ARM64.run (d.load (moveSite b)) (mover a eng b s i) es t
  abi : (StreamAdvance.ARM64.registered os).abi (d.load (moveSite b)) (mover a eng b s i) t
  calls : StreamAdvance.ARM64.allCalls (d.load (moveSite b)) (mover a eng b s i) es t
  scope : ∀ ev ∈ es, StreamAdvance.Registered.eventAllowed os.profile (moveArgs a eng b s) ev
  timeBound : es.length ≤ 768 + 2448 * a.input.offsets.length
  actions : StreamAdvance.Registered.allActions os.profile (moveArgs a eng b s) es = []

end Quic.StreamAcked.ARM64
