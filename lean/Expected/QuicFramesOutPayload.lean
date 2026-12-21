import Expected.QuicFramesOutExecution
import Expected.QuicFramesOutShared
import Expected.QuicCopyBaseline

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def copySite (p : Profile) : Site p := ⟨8,by cases p <;> decide⟩

def copyCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .copy,Copy.Registered.imageSize p + if p = .linuxRV then 2 else 0⟩

def countSlot : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 208
  | .linuxRV => 224
  | _ => 144

def sourceAt (b : Buffers) (q : State) := b.source + q.sent.toBitVec

def copyKey (p : Profile) (b : Buffers) (calls : Calls p) (dst src : Address) (count : Nat) :
    Copy.Registered.Public :=
  ⟨b.child .copy,dst,src,cell p b (countSlot p),childSP p b,
    continuation (calls (copySite p)),count⟩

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

end Quic.FramesOut.Registered
