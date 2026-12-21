import Expected.QuicPacketBuildExecution
import Expected.QuicPacketBuildShared
import Expected.QuicZeroBaseline

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def zeroSite (p : Profile) : Site p := ⟨1,by cases p <;> decide⟩

def zeroCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .clear,Zero.Registered.imageSize p + if p = .linuxRV then 2 else 0⟩

def countSlot : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 160
  | .linuxRV => 176
  | _ => 96

def zeroKey (p : Profile) (b : Buffers) (calls : Calls p) : Zero.Registered.Public :=
  ⟨b.child .clear,b.packet,cell p b (countSlot p),childSP p b,
    continuation (calls (zeroSite p)),160⟩

abbrev ZeroLog := List Zero.Registered.Access

def zeroCharge {α : Type} (charge : α → Nat) : Sum ZeroLog α → Nat :=
  Sum.elim List.length charge

def withZero {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → ZeroLog → Prop) : Children S where
  Log := Sum ZeroLog rest.Log
  run k s t := match k with
    | .clear => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .clear,.inl es => cert s t es
    | .clear,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.PacketBuild.Registered
