import Expected.QuicOnClientHelloExecution
import Expected.QuicRd16Contract

namespace Quic.OnClientHello.Registered

/-- Each of the twelve two-byte fields calls the same registered reader. -/
def withDecoder {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List Rd16.TraceEvent → Prop) : Children S where
  Log := Sum (List Rd16.TraceEvent) rest.Log
  run k s t := match k with
    | .rd16 => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rd16,.inl es => witness s t es
    | .rd16,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnClientHello.Registered
