import Proofs.QuicConnTellCopyFacts
import Proofs.QuicConnTellActionData

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

set_option maxHeartbeats 2000000

structure Move where
  dst : Address
  src : Address
  key : Bool

structure PayloadRoom (b : Buffers) (q : Move) (n : Nat) : Prop where
  src : inside b.state q.src n
  dst : inside b.list q.dst n
  aligned : q.src.toNat % 8 = 0 ∧ q.dst.toNat % 8 = 0
  small : n < 2^64

variable {p : Profile} {b : Buffers} {m : Bytes}  {n count : Nat} {q : Move}

theorem countArea (g : Geometry p b) : inside (b.stack p) (cell p b (countSlot p)) 8 :=
  subinside (Geometry.scratchStack p b) (g.frameWord (by cases p <;> decide) (by decide))

theorem countAligned (g : Geometry p b) : (cell p b (countSlot p)).toNat % 8 = 0 :=
  g.cellAligned (by cases p <;> decide) (by cases p <;> decide)

theorem PayloadRoom.grant (r : PayloadRoom b q n) (g : Geometry p b) (calls : Calls p)
    (valid : (copyCode p b).Valid) (apart : b.list.Disjoint (copyCode p b)) :
    Copy.Registered.EntryGeometry p (copyKey p q.key b calls q.dst q.src n) := by
  have sep : b.list.Disjoint (b.stack p) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
  refine ⟨subvalid g.state r.src,subvalid g.list r.dst,subvalid g.stack (countArea g),
    subvalid g.stack g.childStack,valid,r.aligned.1,r.aligned.2,countAligned g,?_,?_,?_,?_⟩
  · exact fun v hv hit => (List.pairwise_cons.mp g.apart).1 _ (by simp) v (submem r.src hit) (submem r.dst hv)
  · exact fun v hv hit => sep v (submem r.dst hv) (submem (countArea g) hit)
  · exact fun v hv hit => sep v (submem r.dst hv) (submem g.childStack hit)
  · exact fun v hv hit => apart v (submem r.dst hv) hit

end Quic.ConnTell.Registered
