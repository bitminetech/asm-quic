import Expected.QuicFramesOutExecution
import Expected.QuicFramesOutShared
import Expected.QuicVput2Contract

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile Public)

def lengthSite (p : Profile) : Site p := ⟨7,by cases p <;> decide⟩

def lengthCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .length,Vput2.Contract.textSize p⟩

def lengthKey (p : Profile) (b : Buffers) (calls : Calls p) : Public :=
  ⟨b.child .length,scratchAt p b 0,scratchAt p b 8,childSP p b,
    continuation (calls (lengthSite p))⟩

def lengthCharge {α : Type} (p : Profile) (charge : α → Nat) : Sum Public α → Nat :=
  Sum.elim (fun _ => Vput2.Contract.steps p) charge

def withLength {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → Public → Prop) : Children S where
  Log := Sum Public rest.Log
  run k s t := match k with
    | .length => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .length,.inl es => cert s t es
    | .length,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.FramesOut.Registered
