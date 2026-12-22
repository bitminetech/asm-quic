import Expected.QuicOnAckGrowthRound

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.StreamFree.Registered (wordAt written)
open Quic.RingTidy (nextHead nextCount)
def recordBase (b : Buffers) (r : Ring) := b.arena + BitVec.ofNat 64 r.base
def infoWord (b : Buffers) (r : Ring) (i : Nat) :=
  recordBase b r + (BitVec.ofNat 64 i <<< (7 : Nat)) + 16
def recordLive (b : Buffers) (r : Ring) (m : Bytes) (i : Nat) :=
  (wordAt m (infoWord b r i)).getLsbD 24
def trimmed (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  (nextHead (recordLive b r m) r.capacity r.head n,nextCount (recordLive b r m) r.capacity r.head n)
def trimmedState (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  let result := trimmed b r n m
  written (written m (b.connection + 2208) (BitVec.ofNat 64 result.1))
    (b.connection + 2216) (BitVec.ofNat 64 result.2)

variable {b : Buffers} {m mem : Bytes} {r : Ring} {n i : Nat}

end Quic.OnAck.Registered
