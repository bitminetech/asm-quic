import Expected.QuicHandshakeCompleteLayout
import Expected.QuicDiscardSpaceInput

namespace Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord ring)
open Quic.DiscardSpace.Registered (Node Owns Storage Recovery)

structure Handshake (m : Bytes) (n c : Nat) extends Node m n c where
  role : readWord m (c + 16) < 2
  tls : Owns toNode.heap (readWord m (c + 2032)) 8176
  separate : readWord m (c + 2032) ≠ DiscardSpace.send m ⟨c,1⟩ ∧
    readWord m (c + 2032) ≠ DiscardSpace.receive m ⟨c,1⟩ ∧
    (0 < (ring m ⟨c,1⟩).capacity → readWord m (c + 2032) ≠ (ring m ⟨c,1⟩).records)
  storage : server m c → DiscardSpace.discarded m ⟨c,1⟩ = false →
    Storage ⟨c,1⟩ toNode.heap
  recovery : server m c → DiscardSpace.discarded m ⟨c,1⟩ = false → Recovery m n ⟨c,1⟩

abbrev Input (mem : Bytes) (p : Buffers) :=
  Handshake (stateBytes mem p) p.extent (readWord (requestBytes mem p) 0)

end Quic.HandshakeComplete.Registered
