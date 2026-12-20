import Expected.QuicAppFramesMark
import Expected.QuicAppFramesIndex

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev IndexLog := List StreamAt.Registered.TraceEvent

def indexLog (p : Profile) (b : Buffers) (calls : Calls p) :=
  StreamAt.Registered.trace p (indexKey p b calls)

def withIndex {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → IndexLog → Prop) : Children S where
  Log := Sum IndexLog rest.Log
  run k s t := match k with
    | .index => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .index,.inl es => cert s t es
    | .index,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def indexCharge {α : Type} (charge : α → Nat) : Sum IndexLog α → Nat :=
  Sum.elim List.length charge

end Quic.AppFrames.Registered
