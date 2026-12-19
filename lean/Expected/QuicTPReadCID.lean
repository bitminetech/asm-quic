import Expected.QuicTPReadExecution
import Expected.QuicCidIsBaseline

namespace Quic.TPRead.Registered

abbrev CIDTrace := List Quic.Equal.Registered.Event

def withCID {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → CIDTrace → Prop) : Children S where
  Log := Sum CIDTrace rest.Log
  run k s t := match k with
    | .cid => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .cid,.inl es => witness s t es
    | .cid,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.TPRead.Registered
