import Expected.QuicFrameAckExecution
import Expected.QuicFrameAckPacket

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
abbrev Slots := List (Nat × Address)

structure Words (r : Region) (m : Bytes) (xs : Slots) : Prop where
  bounds : ∀ i v, (i,v) ∈ xs → i+8 ≤ r.size
  value : ∀ i v, (i,v) ∈ xs → wordAt m (r.base + BitVec.ofNat 64 i) = v

variable {b : Buffers} {r s : Region} {m t u : Bytes} {xs ys zs : Slots} {i d : Nat} {v w : Address}

def workAt (b : Buffers) (d : Nat) := b.work + BitVec.ofNat 64 d

namespace Working
end Working
end Quic.FrameAck.Registered
