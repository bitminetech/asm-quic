import Expected.QuicFramesOutVarint
import Expected.QuicFramesOutShared
import Expected.QuicFramesOutData

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamRead (address)

def refKindOffset (_p : Profile) := 48
def refValueOffset (_p : Profile) := 56

def refKind (p : Profile) (b : Buffers) := localPtr p b (refKindOffset p)
def refValue (p : Profile) (b : Buffers) := localPtr p b (refValueOffset p)
def refAddress (b : Buffers) (count : UInt64) := address b.packet (AddRef.slotOffset count.toNat)

def refCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .record,match p with
    | .linuxRV => 30
    | .linuxArm | .macosArm | .windowsArm => 44
    | _ => 41⟩

structure RefText (p : Profile) (b : Buffers) : Prop where
  valid : (refCode p b).Valid
  packet : b.record.Disjoint (refCode p b)
  stack : (b.stack p).Disjoint (refCode p b)
  wire : b.wire.Disjoint (refCode p b)
  counts : b.counts.Disjoint (refCode p b)
  protectedData : ∀ v, (refCode p b).Contains v → untouched p b v
  separate : (b.code p).Disjoint (refCode p b)

def withRecord {S E : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → List E → Prop) : Children S where
  Log := Sum (List E) rest.Log
  run k s t := match k with
    | .record => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .record,.inl es => cert s t es
    | .record,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def recordCharge {E α : Type} (charge : α → Nat) : Sum (List E) α → Nat :=
  Sum.elim List.length charge

end Quic.FramesOut.Registered
