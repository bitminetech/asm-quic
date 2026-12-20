import Expected.QuicStreamOutGate

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamRead (address)

def removeCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .remove,match p with
    | .linuxRV => 68
    | .linuxArm | .macosArm | .windowsArm => 84
    | _ => 73⟩

structure RemoveText (p : Profile) (b : Buffers) : Prop where
  valid : (removeCode p b).Valid
  packet : b.record.Disjoint (removeCode p b)
  stack : (b.stack p).Disjoint (removeCode p b)
  wire : b.wire.Disjoint (removeCode p b)
  counts : b.counts.Disjoint (removeCode p b)
  protectedData : ∀ v, (removeCode p b).Contains v → untouched p b v
  separate : (b.code p).Disjoint (removeCode p b)

def withRemove {S E : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → List E → Prop) : Children S where
  Log := Sum (List E) rest.Log
  run k s t := match k with
    | .remove => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .remove,.inl es => cert s t es
    | .remove,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def removeCharge {E α : Type} (charge : α → Nat) : Sum (List E) α → Nat :=
  Sum.elim List.length charge

end Quic.StreamOut.Registered
