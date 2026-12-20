import Expected.QuicStreamFrameAddCall
import Expected.QuicElicitContract

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Public)

def markSite (p : Profile) : Site p := ⟨6,by cases p <;> decide⟩

def markCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .mark,Elicit.Registered.textSize p⟩

structure MarkText (p : Profile) (b : Buffers) : Prop where
  valid : (markCode p b).Valid
  packet : b.record.Disjoint (markCode p b)
  stack : (b.stack p).Disjoint (markCode p b)
  wire : b.wire.Disjoint (markCode p b)
  counts : b.counts.Disjoint (markCode p b)
  separate : (b.code p).Disjoint (markCode p b)

abbrev MarkLog := List Elicit.Registered.TraceEvent

def markKey (p : Profile) (b : Buffers) (calls : Calls p) : Public :=
  ⟨b.child .mark,b.packet+40,b.packet+40,childSP p b,continuation (calls (markSite p))⟩

def markLog (p : Profile) (b : Buffers) (calls : Calls p) :=
  Elicit.Registered.trace p (markKey p b calls)

def withMark {S : Type} (run : S → S → Prop)
    (cert : S → S → MarkLog → Prop) : Children S where
  Log := MarkLog
  run k s t := k = .mark ∧ run s t
  witness k s t es := k = .mark ∧ cert s t es

end Quic.StreamFrame.Registered
