import Expected.QuicFramesOutShared
import Expected.QuicFramesOutExecution
import Expected.QuicAckFrameRegions

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def ackBuffers (p : Profile) (b : Buffers) (r : Address) : AckFrame.Registered.Buffers :=
  ⟨b.child .ack,b.output,scratchAt p b 0,childSP p b,r,b.sprec,scratchAt p b 24,
    fun _ => b.child .varint⟩

def ackSite (p : Profile) : Site p := ⟨1,by cases p <;> decide⟩

def ackText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .ack,(AckFrame.Registered.fetchImage p).length⟩

structure AckText (p : Profile) (b : Buffers) : Prop where
  valid : (ackText p b).Valid
  fixed : ∀ v, (ackText p b).Contains v → untouched p b v
  state : b.state.Disjoint (ackText p b)
  outer : (ackText p b).Disjoint (b.code p)
  put : ¬ (ackText p b).Contains (b.child .varint)

def withAck {S α : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → α → Prop) : Children S where
  Log := Sum α rest.Log
  run k s t := match k with
    | .ack => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .ack,.inl es => cert s t es
    | .ack,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def ackCharge {α β : Type} (count : α → Nat) (charge : β → Nat) :
    Sum (List (AckFrame.Registered.Observation α)) β → Nat :=
  Sum.elim (AckFrame.Registered.cost count) charge

end Quic.FramesOut.Registered
