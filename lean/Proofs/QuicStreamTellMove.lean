import Proofs.QuicStreamTellCopyFacts
import Proofs.QuicStreamTellPortion

namespace Quic.StreamTell.Registered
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

def dataMove (b : Buffers) (count : Nat) (x : Segment) : Move :=
  ⟨actionRecord b count + 32, blockPtr b x + 24⟩

structure PayloadRoom (b : Buffers) (q : Move) (n : Nat) : Prop where
  src : inside b.state q.src n
  dst : inside b.list q.dst n
  aligned : q.src.toNat % 8 = 0 ∧ q.dst.toNat % 8 = 0
  small : n < 2^64
  pos : 0 < n

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Segment} {n count : Nat} {q : Move}

theorem ListReady.transferRoom (data : ListReady b m count (dataBytes n))
    (g : Geometry p b) (span : BlockSpan b x) (pos : 0 < n) (fits : n ≤ x.data.length) :
    PayloadRoom b (dataMove b count x) n := by
  have enough : 32+n ≤ dataBytes n := by unfold dataBytes;omega
  obtain ⟨dst,aligned⟩ := data.record g
  have vs := subvalid g.state (span.valid g)
  have vd := subvalid g.list dst
  have os := offset_nat vs (d := 24) (w := n) (by dsimp;omega) pos
  have od := offset_nat vd (d := 32) enough pos
  dsimp only at os od
  refine ⟨subinside (span.valid g) (inside_offset vs (d := 24) (by dsimp;omega) pos),
    subinside dst (inside_offset vd enough pos),⟨?_,?_⟩,?_,pos⟩
  · change (blockPtr b x + BitVec.ofNat 64 24).toNat % 8 = 0
    have := g.aligned b.arena (by simp)
    have := span.aligned
    rw [os,span.addr g];omega
  · change (actionRecord b count + BitVec.ofNat 64 32).toNat % 8 = 0
    rw [od];omega
  · have := span.fits
    have := g.extent
    omega

theorem countArea (g : Geometry p b) : inside (b.stack p) (cell p b (countSlot p)) 8 :=
  subinside (Geometry.scratchStack p b) (g.frameWord (by cases p <;> decide) (by decide))

theorem countAligned (g : Geometry p b) : (cell p b (countSlot p)).toNat % 8 = 0 :=
  g.cellAligned (by cases p <;> decide) (by cases p <;> decide)

theorem PayloadRoom.grant (r : PayloadRoom b q n) (g : Geometry p b) (calls : Calls p)
    (valid : (copyCode p b).Valid) (apart : b.list.Disjoint (copyCode p b)) :
    Copy.Registered.EntryGeometry p (copyKey p b calls q.dst q.src n) := by
  have sep : b.list.Disjoint (b.stack p) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
  refine ⟨subvalid g.state r.src,subvalid g.list r.dst,subvalid g.stack (countArea g),
    subvalid g.stack g.childStack,valid,r.aligned.1,r.aligned.2,countAligned g,?_,?_,?_,?_⟩
  · exact fun v hv hit => (List.pairwise_cons.mp g.apart).1 _ (by simp) v (submem r.src hit) (submem r.dst hv)
  · exact fun v hv hit => sep v (submem r.dst hv) (submem (countArea g) hit)
  · exact fun v hv hit => sep v (submem r.dst hv) (submem g.childStack hit)
  · exact fun v hv hit => apart v (submem r.dst hv) hit

end Quic.StreamTell.Registered
