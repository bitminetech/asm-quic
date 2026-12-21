import Expected.QuicFramesOutRecordCall
import Expected.QuicFramesOutGate
import Expected.QuicElicitContract

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Public)

def markSite (p : Profile) (k : GateUse) : Site p :=
  ⟨match k with | .crypto => 10 | .ping => 13,
    by cases k <;> cases p <;> decide⟩

def markCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .mark,Elicit.Registered.textSize p⟩

structure MarkText (p : Profile) (b : Buffers) : Prop where
  valid : (markCode p b).Valid
  packet : b.record.Disjoint (markCode p b)
  stack : (b.stack p).Disjoint (markCode p b)
  wire : b.wire.Disjoint (markCode p b)
  counts : b.counts.Disjoint (markCode p b)
  protectedData : ∀ v, (markCode p b).Contains v → untouched p b v
  separate : (b.code p).Disjoint (markCode p b)

abbrev MarkLog := List Elicit.Registered.TraceEvent

def markKey (p : Profile) (b : Buffers) (calls : Calls p) (k : GateUse) : Public :=
  ⟨b.child .mark,b.packet+40,b.packet+40,childSP p b,continuation (calls (markSite p k))⟩

def markLog (p : Profile) (b : Buffers) (calls : Calls p) (k : GateUse) :=
  Elicit.Registered.trace p (markKey p b calls k)

def withMark {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → MarkLog → Prop) : Children S where
  Log := Sum MarkLog rest.Log
  run k s t := match k with
    | .mark => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .mark,.inl es => cert s t es
    | .mark,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def markCharge {α : Type} (charge : α → Nat) : Sum MarkLog α → Nat :=
  Sum.elim List.length charge

end Quic.FramesOut.Registered
