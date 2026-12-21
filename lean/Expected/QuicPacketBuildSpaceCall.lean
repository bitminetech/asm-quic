import Expected.QuicPacketBuildExecution
import Expected.QuicSpaceContract

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev SpaceLog := List Space.Registered.TraceEvent

def withSpace {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → SpaceLog → Prop) : Children S where
  Log := Sum SpaceLog rest.Log
  run k s t := match k with
    | .space => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .space,.inl es => cert s t es
    | .space,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def spaceCharge {α : Type} (charge : α → Nat) : Sum SpaceLog α → Nat :=
  Sum.elim List.length charge

end Quic.PacketBuild.Registered
