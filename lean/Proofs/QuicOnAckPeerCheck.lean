import Proofs.QuicOnAckDecisionReference

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordWritten)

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

theorem checkValidation {b : Buffers} {u : Bytes} {state : State}
    (role : state.isServer = decide (wordAt u (b.connection+16) ≠ 0))
    (confirmed : state.handshakeConfirmed = decide (wordAt u (b.connection+72) &&& 8 ≠ 0))
    (largest : state.largestAcked 1 = optional (prior b u .evidence)) :
    decide (peerCheck b u ≠ .waiting) = state.peerCompletedAddressValidation := by
  have choice (x y v : Address) :
      decide ((if x ≠ 0 then PeerCheck.server else if y ≠ 0 then .confirmed
        else if v = -1 then .waiting else .handshake) ≠ PeerCheck.waiting) =
        (decide (x ≠ 0) || (optional v).isSome || decide (y ≠ 0)) := by
    by_cases a : x = 0 <;> by_cases c : y = 0 <;> by_cases d : v = -1 <;>
      simp [optional,a,c,d] <;> split <;> simp_all
  rw [State.peerCompletedAddressValidation,role,confirmed,largest]
  exact choice _ _ _

theorem checkCounter (choice : PeerCheck) (b : Buffers) (u : Bytes) :
    wordAt (choice.apply b u) (b.connection+2296) =
    if choice = .waiting then wordAt u (b.connection+2296) else 0 := by
  unfold PeerCheck.apply
  split
  · rfl
  exact wordWritten _ _ _

end Quic.OnAck.Registered
