import Proofs.QuicAckFramePosition
namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {p : Profile} {m s t : Bytes} {x : Input}

theorem startFits (h : 40 ≤ room x) : x.start < 1184 := by unfold room at h;omega

theorem tagPacket (g : Geometry p b) (h : 40 ≤ room x) (view : SamePacket b m s)
    (store : ByteWrite s t (dest b x.start) 2) :
    packet b m t x.start [2] := by
  have fit := startFits h
  exact (packet.empty (i := x.start) (by omega) view).append (store.packet g fit)

theorem highWord (g : Geometry p b) (h : Inputs b m x) (stable : Stable p b s m) :
    Word p b s (rangeAt b 0 + 8) (number x.first.high) := by
  rw [range_high]
  exact (h.rangeWords g stable (i := 0) (r := x.first) rfl).2

end Quic.AckFrame.Registered
