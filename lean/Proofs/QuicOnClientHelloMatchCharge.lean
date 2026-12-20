import Proofs.QuicOnClientHelloHeaderCharge
import Proofs.QuicOnClientHelloMatcher

namespace Quic.OnClientHello.Registered

abbrev MatchLog (α : Type) :=
  Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent)
    (Sum (List AlpnLibp2p.Access) (Sum (List SigalgsOk.Access) α)))

def signatureCharge {α : Type} (rest : α → Nat) : Sum (List SigalgsOk.Access) α → Nat
  | .inl es => es.length
  | .inr log => rest log

def protocolCharge {α : Type} (rest : α → Nat) : Sum (List AlpnLibp2p.Access) α → Nat
  | .inl es => es.length
  | .inr log => rest log

def matchCharge {α : Type} (rest : α → Nat) : MatchLog α → Nat :=
  wordCharge (octetCharge (protocolCharge (signatureCharge rest)))

end Quic.OnClientHello.Registered
