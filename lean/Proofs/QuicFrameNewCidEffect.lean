import Proofs.QuicFrameNewCidIntent
import Proofs.QuicFrameNewCidCopy

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes)

def update (b : Buffers) (m : Bytes) (h : Prefix) : Action → Bytes
  | .keep => m
  | .installCurrent => installed b m (marked b m) h 104
  | .installSpare => installed b m m h 160
  | .promote => cleared b (promote b (marked b m))
  | .promoteAndFill => installed b m (promote b (marked b m)) h 160
  | .clearSpare => cleared b m

def effect (b : Buffers) (m : Bytes) (h : Prefix) : Decision → Bytes
  | .reject code => report b m code (h.cursor+1+h.size+16)
  | .accept floor id act =>
    report b (saveDecision b (update b m h act) floor id) 0 (h.cursor+1+h.size+16)

end Quic.FrameNewCid.Registered
