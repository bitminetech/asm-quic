import Expected.QuicStreamFrameReaderCall

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamRead (address)

def slotIndex (b : Buffers) := AddRef.slotOffset b.q.gate.referenceCount.toNat
def recordSlot (b : Buffers) := address b.packet (slotIndex b)

def addCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .append,match p with
    | .linuxRV => 30
    | .linuxArm | .macosArm | .windowsArm => 44
    | _ => 41⟩

structure AddText (p : Profile) (b : Buffers) : Prop where
  valid : (addCode p b).Valid
  packet : b.record.Disjoint (addCode p b)
  stack : (b.stack p).Disjoint (addCode p b)
  wire : b.wire.Disjoint (addCode p b)
  counts : b.counts.Disjoint (addCode p b)
  separate : (b.code p).Disjoint (addCode p b)

def withAppend {S E : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → List E → Prop) : Children S where
  Log := Sum (List E) rest.Log
  run k s t := match k with
    | .append => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .append,.inl es => cert s t es
    | .append,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def addCharge {E α : Type} (charge : α → Nat) : Sum (List E) α → Nat :=
  Sum.elim List.length charge

end Quic.StreamFrame.Registered
