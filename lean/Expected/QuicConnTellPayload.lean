import Expected.QuicConnTellExecution
import Expected.QuicConnTellShared
import Expected.QuicCopyBaseline

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def copySite (p : Profile) (key : Bool) : Site p :=
  if key then ⟨4,by cases p <;> decide⟩ else ⟨3,by cases p <;> decide⟩

def copyCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .copy,Copy.Registered.imageSize p + if p = .linuxRV then 2 else 0⟩

abbrev countSlot := sharedOffset

def copyKey (p : Profile) (key : Bool) (b : Buffers) (calls : Calls p) (dst src : Address) (count : Nat) :
    Copy.Registered.Public :=
  ⟨b.child .copy,dst,src,cell p b (countSlot p),childSP p b,
    continuation (calls (copySite p key)),count⟩

abbrev CopyLog := List Copy.Registered.Access

def copyCharge {α : Type} (charge : α → Nat) : Sum CopyLog α → Nat :=
  Sum.elim List.length charge

def withCopy {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → CopyLog → Prop) : Children S where
  Log := Sum CopyLog rest.Log
  run k s t := match k with
    | .copy => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .copy,.inl es => cert s t es
    | .copy,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.ConnTell.Registered
