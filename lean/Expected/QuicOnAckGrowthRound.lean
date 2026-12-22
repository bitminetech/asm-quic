import Expected.QuicOnAckGrowthEffect
import Expected.QuicOnAckSentStorage

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
def growthChoice (b : Buffers) (f : Address) (r : Ring) (i : Nat) (m : Bytes) :=
  let v := slotPtr b r i
  let row := packetRow m v
  if row.info &&& 134217728 = 0 then none
  else some (growthInput b (unmark m v row) row f)

def growOne (b : Buffers) (f : Address) (r : Ring) (i : Nat) (m : Bytes) :=
  let v := slotPtr b r i
  let row := packetRow m v
  if row.info &&& 134217728 = 0 then m
  else growthEffect b (unmark m v row) row f

def growthPrefix (b : Buffers) (f : Address) (r : Ring) (initial : Bytes) : Nat → Bytes
  | 0 => initial
  | i+1 => growOne b f r i (growthPrefix b f r initial i)

variable {b : Buffers} {m : Bytes} {r : Ring} {i n : Nat} {f : Address}

end Quic.OnAck.Registered
