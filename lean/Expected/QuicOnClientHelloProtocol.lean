import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.Registered

def protocolSite (p : Put24.Contract.Profile) : Site p := ⟨17, by cases p <;> decide⟩
def withProtocol {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List AlpnLibp2p.Access → Prop) : Children S where
  Log := Sum (List AlpnLibp2p.Access) rest.Log
  run k s t := match k with
    | .alpn => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .alpn,.inl es => witness s t es
    | .alpn,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnClientHello.Registered
