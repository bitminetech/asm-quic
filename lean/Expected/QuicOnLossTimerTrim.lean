import Expected.QuicOnLossTimerDetectorData

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)

def recordBase (b : Buffers) (r : Ring) := b.state + BitVec.ofNat 64 r.base
def infoWord (b : Buffers) (r : Ring) (i : Nat) :=
  recordBase b r + (BitVec.ofNat 64 i <<< (7 : Nat)) + 16
def recordLive (b : Buffers) (r : Ring) (m : Bytes) (i : Nat) :=
  (atWord m (infoWord b r i)).getLsbD 24
def trimmed (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  tidy (recordLive b r m) r.capacity r.head n
def trimmedState (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  let result := trimmed b r n m
  storeWord (storeWord m (b.connection + 2208) (BitVec.ofNat 64 result.1))
    (b.connection + 2216) (BitVec.ofNat 64 result.2)

end Quic.OnLossTimer.Registered
