import Expected.QuicConnTellExecution
import Expected.QuicRoomContract
import Expected.QuicConnTellShared

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Room.Registered (Machine TraceEvent)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

structure RoomRun (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  entry : m.admitted l s
  ran : m.fetched l s es t

def roomSite (p : Profile) (i : Fin 3) : Site p :=
  ⟨[0,7,9][i.val]'i.isLt,by cases p <;> revert i <;> decide⟩

def roomKey (p : Profile) (b : Buffers) (calls : Calls p) (i : Fin 3) : Room.Registered.Key :=
  ⟨b.child .room,b.actions,b.reserve,cell p b (sharedOffset p),childSP p b,
    continuation (calls (roomSite p i))⟩

abbrev RoomLog := List TraceEvent

def withRoom {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → RoomLog → Prop) : Children S where
  Log := Sum RoomLog rest.Log
  run k s t := match k with
    | .room => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .room,.inl es => cert s t es
    | .room,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.ConnTell.Registered
