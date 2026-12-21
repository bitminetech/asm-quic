import Proofs.QuicFrameAckSpaceLink
import Proofs.QuicFrameAckPacket

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {x : Packet} {b : Buffers} {m t : Bytes} {p : Profile} {xs ys : Slots}

def selectSpace (q : Input) : SpaceID :=
  if q.space = 0 then .initial else if q.space = 1 then .handshake else .application

theorem Packet.Valid.select (h : x.Valid b m) : x.q.space = (selectSpace x.q).value := by
  have := h.space
  unfold selectSpace
  split
  · assumption
  split
  · assumption
  change x.q.space = 2
  bv_omega

theorem SpaceID.offset_eq (k : SpaceID) :
    k.offset + 8 = BitVec.ofNat 64 (352 + 496*k.value.toNat) := by cases k <;> decide

theorem Packet.Valid.nextWord (h : x.Valid b m) (g : Geometry p b)
    (work : Working p b m t xs ys) :
    wordAt t (b.connection + (selectSpace x.q).offset + 8) = x.nextPN := by
  have fit : 352 + 496*x.q.space.toNat + 8 ≤ 2520 := by have := h.space; omega
  rw [BitVec.add_assoc,SpaceID.offset_eq,← h.select,work.field g fit]
  exact h.next

end Quic.FrameAck.Registered
