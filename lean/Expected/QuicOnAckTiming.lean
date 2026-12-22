import Expected.QuicOnAckSampleEffect

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
inductive Timing where
  | skip
  | unset
  | reversed
  | sample (delta : Address)
  deriving DecidableEq

def timing (z : Evidence) (now : Address) : Timing :=
  if z.flags &&& 6 ≠ 6 then .skip
  else if now = -1 then .unset
  else if now.toNat < (z.stamp.getD 0).toNat then .reversed
  else .sample (now - z.stamp.getD 0)

def Timing.apply (b : Buffers) (m : Bytes) (delay : Address) : Timing → Bytes
  | .sample v => sampleEffect b m v delay
  | _ => m

end Quic.OnAck.Registered
