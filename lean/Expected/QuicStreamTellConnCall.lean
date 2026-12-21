import Expected.QuicStreamTellExecution
import Expected.QuicConnHandleContract
import Expected.QuicStreamTellShared

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.ConnHandle.Registered (Machine TraceEvent)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

structure ConnHandleRun (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  entry : m.admitted l s
  ran : m.fetched l s es t

def connSite (p : Profile) : Site p := ⟨3,by cases p <;> decide⟩

def connKey (p : Profile) (b : Buffers) (calls : Calls p) (output : Address) :
    ConnHandle.Registered.Public :=
  ⟨b.child .connHandle,b.arena+912,b.connection,output,childSP p b,
    continuation (calls (connSite p))⟩

abbrev ConnHandleLog := List TraceEvent

def withConnHandle {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → ConnHandleLog → Prop) : Children S where
  Log := Sum ConnHandleLog rest.Log
  run k s t := match k with
    | .connHandle => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .connHandle,.inl es => cert s t es
    | .connHandle,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamTell.Registered
