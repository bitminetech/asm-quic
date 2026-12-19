import Expected.QuicTPReadExecution

namespace Quic.TPRead.Registered

/-- The reader has three varint sites. The remaining children implement
    CID comparison and token copying, with their own event types. -/
def withDecoder {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List Vget.TraceEvent → Prop) : Children S where
  Log := Sum (List Vget.TraceEvent) rest.Log
  run k s t := match k with
    | .varint => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .varint,.inl es => witness s t es
    | .varint,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.TPRead.Registered
