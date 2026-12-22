import Expected.QuicOnAckFields
import Proofs.QuicOnAckReadWord

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid wordAt subinside)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {d n : Nat}

theorem Installed.field (h : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 2520) : wordAt t (b.connection + BitVec.ofNat 64 d) =
      wordAt m (b.connection + BitVec.ofNat 64 d) :=
  sameWord g.state (g.connHit fit (by decide)) fun _ hit => h.arena g hit

end Quic.OnAck.Registered
