import Expected.QuicStreamTellExecution
import Expected.QuicStreamTellShared
import Expected.QuicStreamHandleImages
import Expected.QuicHandleContract

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def streamSite (p : Profile) (j : Fin 5) : Site p :=
  ⟨[2,6,11,14,17][j.val]'j.isLt,by cases p <;> revert j <;> decide⟩

structure InnerLink {p : Profile} (inner : Load p) (calls : Calls p) : Prop where
  entry : inner.linkedEntry = StreamHandle.Linked.calleeEntry p
  site : inner.linkedCall = StreamHandle.Linked.entry p + BitVec.ofNat 64 (StreamHandle.Linked.calleeCall p)
  slide : inner.slide = (calls (streamSite p 0)).slide

abbrev StreamLog := List Handle.Registered.TraceEvent

def withStreamHandle {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → StreamLog → Prop) : Children S where
  Log := Sum StreamLog rest.Log
  run k s t := match k with
    | .streamHandle => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .streamHandle,.inl es => cert s t es
    | .streamHandle,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamTell.Registered
