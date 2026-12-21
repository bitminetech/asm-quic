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

theorem Geometry.connRegion (g : Geometry p b) : inside b.state b.connection 2520 :=
  inside_offset g.state g.conn (by decide)

theorem Geometry.connHit (g : Geometry p b) (fit : d+n ≤ 2520) (pos : 0 < n) :
    inside b.state (b.connection + BitVec.ofNat 64 d) n :=
  subinside g.connRegion (inside_offset (subvalid g.state g.connRegion) fit pos)

theorem Geometry.connAligned (g : Geometry p b) (fit : d+8 ≤ 2520) (al : d%8 = 0) :
    (b.connection + BitVec.ofNat 64 d).toNat%8 = 0 := by
  rw [offset_nat (subvalid g.state g.connRegion) fit (by decide),g.connection_nat]
  have ar := g.aligned b.arena (by simp)
  have := g.connAlign
  omega

theorem Installed.field (h : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 2520) : wordAt t (b.connection + BitVec.ofNat 64 d) =
      wordAt m (b.connection + BitVec.ofNat 64 d) :=
  sameWord g.state (g.connHit fit (by decide)) fun _ hit => h.arena g hit

def snapshot (b : Buffers) (m : Bytes) := wordAt m (b.connection+72) &&& 262144

end Quic.OnAck.Registered
