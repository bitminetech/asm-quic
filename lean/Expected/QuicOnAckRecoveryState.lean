import Expected.QuicDetectLossCost
import Expected.QuicOnAckDetectorAgrees
import Expected.QuicOnAckPeerCheck
import Expected.QuicOnAckTimerInputs
import Expected.QuicOnAckTiming
import Expected.QuicOnAckTrim

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring)
open Quic.StreamFree.Registered (wordAt)
def growthKey (b : Buffers) (r : Ring) (f : Address) (w : Bytes) (j : Nat) :=
  growthChoice b f r j (growthPrefix b f r w j)

def cleaned (b : Buffers) (r : Ring) (n : Nat) (f : Address) (w : Bytes) :=
  trimmedState b r n (growthPrefix b f r w n)

def validated (b : Buffers) (r : Ring) (n : Nat) (f : Address) (w : Bytes) :=
  let t := cleaned b r n f w
  (peerCheck b t).apply b t

def recoveryLimit (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input) (n : Nat) :=
  100 + DetectLoss.Registered.budget (detectBuffers p b) x + n*913

def TimerAgrees (b : Buffers) (m u : Bytes) :=
  ∀ p ∈ b.clock :: SetLossTimer.RFC9002.readSlots b.connection, wordAt m p = wordAt u p

structure RecoveryAgrees (b : Buffers) (r : Ring) (n : Nat) (f g : Address) (w v : Bytes) : Prop where
  growth : ∀ j < n, growthKey b r f w j = growthKey b r g v j
  live : ∀ i < r.capacity, recordLive b r (growthPrefix b f r w n) i =
    recordLive b r (growthPrefix b g r v n) i
  peer : peerCheck b (cleaned b r n f w) = peerCheck b (cleaned b r n g v)
  timer : TimerAgrees b (validated b r n f w) (validated b r n g v)

end Quic.OnAck.Registered
