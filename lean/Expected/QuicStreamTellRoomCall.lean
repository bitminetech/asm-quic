import Expected.QuicStreamTellExecution
import Expected.QuicRoomContract
import Expected.QuicStreamTellShared

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Room.Registered (Machine TraceEvent)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

structure RoomRun (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  entry : m.admitted l s
  ran : m.fetched l s es t

def roomSite (p : Profile) (i : Fin 5) : Site p :=
  ⟨[0,4,9,12,15][i.val]'i.isLt,by cases p <;> revert i <;> decide⟩

def reserveSlot : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 120
  | .linuxRV => 136
  | _ => 24

def roomKey (p : Profile) (b : Buffers) (calls : Calls p) (i : Fin 5) : Room.Registered.Key :=
  ⟨b.child .room,b.actions,cell p b (reserveSlot p),cell p b (sharedOffset p),childSP p b,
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

end Quic.StreamTell.Registered
