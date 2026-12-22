import Reference.QuicPeerIDOk
import Expected.QuicPeerIDOkLinked
import Expected.QuicReseedMemory

namespace Quic.PeerIDOk
open Quic.Baseline
export Quic.Reseed (View Words offset collect LittleEndian)

def idSize (n : Nat) := if n ≤ 42 then n + 2 else 34

def result (m : View) (tls : Address) (n k : Nat) :=
  reference (collect m (tls+320) n) (collect m (tls+656) k)

end Quic.PeerIDOk
