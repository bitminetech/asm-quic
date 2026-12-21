import Proofs.QuicStreamTellDataBytes
import Proofs.QuicStreamTellPublishedList

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {p : Profile} {initial m : Bytes} {q : Request}
    {s : State} {start : Nat} {x : Segment}

def selectedSize (q : Request) (s : State) (x : Segment) :=
  portion (room q s) x.data.length

theorem selectedBounds (fits : 40 ≤ room q s) (positive : 0 < x.data.length) :
    0 < selectedSize q s x ∧ selectedSize q s x ≤ x.data.length := by
  unfold selectedSize portion budget
  omega

theorem PublishedList.data (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (span : BlockSpan b x) (content : SegmentAt (localBytes b m) x)
    (enough : 40 ≤ room q s) (positive : 0 < x.data.length) :
    PublishedList b initial (dataMemory b m q s.count (selectedSize q s x) x)
      start q (takeData s x (selectedSize q s x)) := by
  obtain ⟨pos,fits⟩ := selectedBounds enough positive
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have out := lst.emit (e := .data (x.data.take (selectedSize q s x))) g
    (by unfold selectedSize;rw [dataSize];exact ready.dataFrame g q x pos)
    (ready.dataRecord g span content pos fits q)
  exact out.advance g (by intros;rfl) rfl rfl

end Quic.StreamTell.Registered
