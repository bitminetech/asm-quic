import Expected.QuicConfirmLayout
import Expected.QuicDiscardSpaceInput

namespace Quic.Confirm.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord ring Request)
open Quic.DiscardSpace.Registered (Loan Owns)

structure Client (m : Bytes) (n c : Nat) extends Loan m n ⟨c,1⟩ where
  client : readWord m (c + 16) = 0
  tls : readWord m (c + 2032) = 0 ∨ Owns toLoan.heap (readWord m (c + 2032)) 8176
  separate : readWord m (c + 2032) ≠ 0 →
    readWord m (c + 2032) ≠ DiscardSpace.send m ⟨c,1⟩ ∧
    readWord m (c + 2032) ≠ DiscardSpace.receive m ⟨c,1⟩ ∧
    (0 < (ring m ⟨c,1⟩).capacity → readWord m (c + 2032) ≠ (ring m ⟨c,1⟩).records)

abbrev Input (mem : Bytes) (p : Buffers) :=
  Client (stateBytes mem p) p.extent (readWord (requestBytes mem p) 0)

end Quic.Confirm.Registered
