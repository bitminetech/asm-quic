import Expected.QuicConnTellExecution
import Expected.QuicStreamAtContract
import Expected.QuicConnTellShared

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAt.Registered (Machine TraceEvent)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

structure StreamAtRun (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  entry : m.admitted l s
  ran : m.fetched l s es t

def lookupSite (p : Profile) : Site p := ⟨5,by cases p <;> decide⟩

def lookupKey (p : Profile) (b : Buffers) (calls : Calls p) :
    StreamAt.Registered.Public :=
  ⟨b.child .streamAt,b.arena+928,scratchAt p b 16,scratchAt p b 24,childSP p b,
    continuation (calls (lookupSite p))⟩

abbrev StreamAtLog := List TraceEvent

def withStreamAt {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → StreamAtLog → Prop) : Children S where
  Log := Sum StreamAtLog rest.Log
  run k s t := match k with
    | .streamAt => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .streamAt,.inl es => cert s t es
    | .streamAt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.ConnTell.Registered
