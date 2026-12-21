import Requirements.QuicVget
import Expected.QuicFrameAckExecution

namespace Quic.FrameAck.Registered

def withSingle {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List Vget.TraceEvent → Prop) : Children S where
  Log := Sum (List Vget.TraceEvent) rest.Log
  run k s t := match k with
    | .single => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .single,.inl es => witness s t es
    | .single,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.FrameAck.Registered
