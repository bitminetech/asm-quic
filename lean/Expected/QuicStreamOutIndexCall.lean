import Expected.QuicStreamOutExecution
import Expected.QuicStreamOutIndex

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def withIndex {S : Type} (rest : Children S)
    (run : S → List StreamIndex.Registered.TraceEvent → S → Prop) (granted : S → Prop) : Children S where
  Log := Sum (List StreamIndex.Registered.TraceEvent) rest.Log
  run k s t := match k with
    | .index => ∃ es, run s es t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .index,.inl es => granted s ∧ run s es t
    | .index,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamOut.Registered
