import Expected.QuicOnClientHelloExecution
import Expected.QuicRd8Contract

namespace Quic.OnClientHello.Registered

inductive ByteField where
  | session
  | methods
  | method
  | versions
  deriving DecidableEq

/-- All four single-byte read sites dispatch to the registered byte reader. -/
def withByteDecoder {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List Rd8.TraceEvent → Prop) : Children S where
  Log := Sum (List Rd8.TraceEvent) rest.Log
  run k s t := match k with
    | .rd8 => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rd8,.inl es => witness s t es
    | .rd8,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnClientHello.Registered
