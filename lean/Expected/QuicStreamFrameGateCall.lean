import Expected.QuicStreamFrameGate

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open MayElicit.Contract

structure GateLoad {p : Profile} (l ring : Load p) (b : Buffers) : Prop where
  target : ring.linkedEntry = (MayElicit.coordinates p).ring
  branch : ring.linkedCall = (MayElicit.coordinates p).call
  slide : ring.slide = l.slide
  code : GateText p b ring

def withGate {S : Type} (rest : Children S)
    (run : S → Observations → S → Prop) (granted : S → Prop) : Children S where
  Log := Sum Observations rest.Log
  run k s t := match k with
    | .admission => ∃ es, run s es t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .admission,.inl es => granted s ∧ run s es t
    | .admission,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamFrame.Registered
