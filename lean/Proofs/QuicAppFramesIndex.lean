import Expected.QuicAppFramesIndexCall
import Proofs.QuicAppFramesMark
import Proofs.QuicAppFramesCells

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid submem subinside wordAt)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def lookupEdge (p : Profile) : StreamAt.Registered.Site :=
  (StreamAt.Registered.incoming p)[2]'(by cases p <;> decide)

def lookupBytes (p : Profile) := (lookupEdge p).call ++ (lookupEdge p).continuation

theorem lookupWindow (p : Profile) :
    Call.lookup.offset p + (lookupBytes p).length ≤ (fetchImage p).length ∧
    0 < (lookupBytes p).length ∧
    ((fetchImage p).drop (Call.lookup.offset p)).take (lookupBytes p).length = lookupBytes p := by
  cases p <;> decide +kernel

theorem indexTarget (placed : Located l calls b) :
    (calls (indexSite p)).actualEntry = b.child .index := (Call.lookup.target placed).symm

theorem indexSpan (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls) :
    inside (b.code p) (calls (indexSite p)).actualCall (lookupBytes p).length := by
  rw [show indexSite p = Call.lookup.index p by rfl,Call.atCall _ linked placed bound]
  exact inside_offset g.code (lookupWindow p).1 (lookupWindow p).2.1

theorem indexIn (g : Geometry p b) :
    inside (b.scratch p) (indexInput p b) 8 :=
  g.frameWord (off := indexOffset p) (by cases p <;> decide) (by decide)

theorem indexOut (g : Geometry p b) :
    inside (b.scratch p) (indexOutput p b) 8 :=
  g.frameWord (off := indexOffset p+8) (by cases p <;> decide) (by decide)

theorem indexStack (g : Geometry p b) :
    inside (b.stack p) (indexOutput p b) 8 :=
  subinside (Geometry.scratchStack _ _) (indexOut g)

theorem indexTable (g : Geometry p b) : inside b.state (tablePtr b) 8 := by
  have := g.conn
  have := g.connStart
  have := g.tableEnd
  exact inside_offset g.state (d := 928) (by change 928+8 ≤ b.q.arena;omega) (by decide)

theorem indexTableAlign (g : Geometry p b) : (tablePtr b).toNat % 8 = 0 := by
  have loc : (tablePtr b).toNat = b.arena.toNat + 928 := by
    have := g.conn
    have := g.connStart
    have := g.tableEnd
    exact offset_nat g.state (d := 928) (w := 8) (by change 928+8 ≤ b.q.arena;omega) (by decide)
  rw [loc,Nat.add_mod,g.aligned _ (by simp)]

theorem indexInNat (g : Geometry p b) :
    (indexInput p b).toNat = (b.fp p).toNat + indexOffset p :=
  offset_nat g.frameValid (w := 8) (by change _ ≤ frame p;cases p <;> decide) (by decide)

theorem indexOutNat (g : Geometry p b) :
    (indexOutput p b).toNat = (b.fp p).toNat + (indexOffset p + 8) :=
  offset_nat g.frameValid (w := 8) (by change _ ≤ frame p;cases p <;> decide) (by decide)

theorem indexInAlign (g : Geometry p b) : (indexInput p b).toNat % 8 = 0 := by
  rw [indexInNat g]
  have := g.fp_aligned
  have : indexOffset p % 8 = 0 := by cases p <;> decide
  omega

theorem indexOutAlign (g : Geometry p b) : (indexOutput p b).toNat % 8 = 0 := by
  rw [indexOutNat g]
  have := g.fp_aligned
  have : indexOffset p % 8 = 0 := by cases p <;> decide
  omega

theorem indexSeparate (g : Geometry p b) :
    (Region.mk (indexOutput p b) 8).Disjoint ⟨indexInput p b,8⟩ := by
  intro v x y
  simp only [Region.Contains,indexInNat g,indexOutNat g] at x y
  omega

theorem indexArena (g : Geometry p b) :
    (Region.mk (indexOutput p b) 8).Disjoint b.state :=
  fun v hit hv => (List.pairwise_cons.mp g.apart).1 _ (by simp) v hv (submem (indexStack g) hit)

theorem indexCode (g : Geometry p b) (z : IndexRegion p b) :
    (Region.mk (indexOutput p b) 8).Disjoint (indexText p b) :=
  fun v hit => z.stack v (submem (indexStack g) hit)

theorem IndexRegion.protected (z : IndexRegion p b) (g : Geometry p b) {v : Address}
    (hit : (indexText p b).Contains v) : ¬ Writable p b v := by
  rintro (⟨r,mem,live⟩|hv|hv|hv|hv)
  · exact z.state v (submem (g.changedInside mem) live) hit
  · exact z.record v hv hit
  · exact z.wire v hv hit
  · exact z.counts v hv hit
  · exact z.stack v (submem (Geometry.scratchStack _ _) hv) hit

theorem indexResult (g : Geometry p b) (i : UInt32) :
    StreamAt.result (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 i.toNat) =
      BitVec.ofNat 64 (b.streamOffset i) := by
  obtain ⟨n,_,bound,pos,_⟩ := g.table
  unfold StreamAt.tableOffset at pos
  have := UInt32.toNat_lt i
  rw [StreamAt.result,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rfl

end Quic.AppFrames.Registered
