import Expected.QuicRd8Contract
import Proofs.QuicOnClientHelloFrontPublic

namespace Quic.OnClientHello.Registered

def octetCharge {α : Type} (rest : α → Nat) : Sum (List Rd8.TraceEvent) α → Nat
  | .inl es => es.length
  | .inr log => rest log

end Quic.OnClientHello.Registered
