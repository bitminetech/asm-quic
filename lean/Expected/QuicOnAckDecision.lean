import Expected.QuicOnAckMark

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
inductive Decision where
  | keep
  | increase
  | first
  | server
  | confirmed
  | validated
  deriving DecidableEq

def decision (b : Buffers) (q : Request) (k : SpaceID) (m : Bytes) : Decision :=
  if prior b m k ≠ -1 then
    if (largest b m).toNat ≤ (prior b m k).toNat then .keep else .increase
  else if q.space ≠ 1 then .first
  else if wordAt m (b.connection+16) ≠ 0 then .server
  else if wordAt m (b.connection+72) &&& 8 ≠ 0 then .confirmed
  else .validated

def Decision.update (d : Decision) (b : Buffers) (m : Bytes) (k : SpaceID) : Bytes :=
  if d = .keep then m else saveLargest b m k

def Decision.flags (d : Decision) : Address := if d = .validated then 8 else 0

end Quic.OnAck.Registered
