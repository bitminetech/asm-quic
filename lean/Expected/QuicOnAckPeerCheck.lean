import Expected.QuicOnAckDecisionReference

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
inductive PeerCheck where
  | server
  | confirmed
  | handshake
  | waiting
  deriving DecidableEq

def peerCheck (b : Buffers) (u : Bytes) : PeerCheck :=
  if wordAt u (b.connection+16) ≠ 0 then .server
  else if wordAt u (b.connection+72) &&& 8 ≠ 0 then .confirmed
  else if prior b u .evidence = -1 then .waiting else .handshake

def PeerCheck.apply (choice : PeerCheck) (b : Buffers) (u : Bytes) :=
  if choice = .waiting then u else written u (b.connection+2296) 0

end Quic.OnAck.Registered
