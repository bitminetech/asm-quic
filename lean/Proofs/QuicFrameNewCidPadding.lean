import Proofs.QuicFrameNewCidPromotion

namespace Quic.FrameNewCid.Registered
open Quic.HeapAlloc (Bytes)

def padded (b : Buffers) (m : Bytes) (off : Nat) (h : Prefix) :=
  let m := saveWord b m (off+0) h.size
  let m := saveWord b m (off+8) 0
  let m := saveWord b m (off+16) 0
  let m := saveWord b m (off+24) 0
  saveWord b m (off+32) h.seq

end Quic.FrameNewCid.Registered
