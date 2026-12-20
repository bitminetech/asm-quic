import Expected.QuicStreamOutIndex
import Proofs.QuicStreamOutBranch
import Proofs.QuicStreamOutStack
import Proofs.QuicStreamFreeRelease
import Proofs.QuicStreamIndexArithmetic

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside readsImage)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem index_edge (p : Profile) :
    let c := callSite (indexSite p)
    let edge := c.edge
    c.entry = StreamIndex.Registered.linkedEntry p ∧
    ∃ site ∈ StreamIndex.Registered.incoming p,
    edge.site = StreamIndex.Registered.linkedEntry p + BitVec.ofNat 64 site.offset ∧
    site.setup = edge.setup ∧ site.stackInput = indexOffset p ∧
    site.call = edge.call ∧ site.continuation = edge.resume ∧
    site.stackOutput = indexOffset p + 8 := by
  cases p <;> refine ⟨rfl,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩ <;>
    decide +kernel

theorem index_window (p : Profile) :
    let e := (callSite (indexSite p)).edge
    let d := Call.lookup.offset p - e.setup.length
    let text := e.setup ++ e.call ++ e.resume
    d + text.length ≤ (fetchImage p).length ∧
      0 < text.length ∧ ((fetchImage p).drop d).take text.length = text := by
  cases p <;> decide +kernel

namespace Geometry
variable (g : Geometry p b)
include g

theorem inverse : StreamIndex.result (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 b.streamOffset) =
    b.q.slot.toBitVec.setWidth 64 := by
  obtain ⟨layout,_,_,idx,_⟩ := g.layout
  rw [StreamIndex.inverse layout]
  apply BitVec.eq_of_toNat_eq
  simpa using idx

theorem indexCells :
    inside (b.scratch p) (indexInput p b) 8 ∧ inside (b.scratch p) (indexOutput p b) 8 ∧
    (indexInput p b).toNat = (b.fp p).toNat + indexOffset p ∧
    (indexOutput p b).toNat = (b.fp p).toNat + indexOffset p + 8 := by
  have f : indexOffset p + 8 ≤ frame p := by cases p <;> decide
  have h : indexOffset p + 8 + 8 ≤ frame p := by cases p <;> decide
  exact ⟨g.frameWord f (by decide),g.frameWord h (by decide),
    offset_nat g.frameValid f (by decide),(offset_nat g.frameValid h (by decide)).trans
      (Nat.add_assoc _ _ _).symm⟩

theorem tableCell : inside b.state (tablePtr b) 8 ∧
    (tablePtr b).toNat = b.arena.toNat + 928 ∧ (tablePtr b).toNat % 8 = 0 := by
  have := g.connStart
  have := g.conn
  have := g.position
  have := g.streamEnd
  have fit : 928+8 ≤ b.state.size := by simp only [Buffers.state]; omega
  have addr : (tablePtr b).toNat = b.arena.toNat + 928 := offset_nat g.state fit (by decide)
  have align := g.aligned b.arena (by simp)
  exact ⟨inside_offset g.state fit (by decide),addr,by omega⟩

theorem indexAligned : (indexInput p b).toNat % 8 = 0 ∧ (indexOutput p b).toNat % 8 = 0 := by
  obtain ⟨_,_,a,c⟩ := g.indexCells
  have := g.fp_aligned
  have : indexOffset p % 8 = 0 := by cases p <;> decide
  rw [a,c]
  omega

theorem indexApart :
    (Region.mk (indexOutput p b) 8).Disjoint b.state ∧
    (Region.mk (indexOutput p b) 8).Disjoint ⟨indexInput p b,8⟩ := by
  obtain ⟨_,out,a,c⟩ := g.indexCells
  constructor
  · intro v hit state
    exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v state
      (submem (scratchStack p b) (submem out hit))
  · intro v hit other
    simp only [Region.Contains] at hit other
    omega

theorem indexLink (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamIndex.Registered.LinkedCall p (calls (indexSite p)) read exec
      (indexInput p b) (indexOutput p b) (b.fp p) := by
  obtain ⟨entry,site,mem,pc,setup,arg,call,resume,ret⟩ := index_edge p
  obtain ⟨dest,atPC,_⟩ := bound (indexSite p)
  refine ⟨dest.trans entry,site,mem,atPC.trans pc,by rw [arg]; rfl,by rw [ret]; rfl,?_⟩
  dsimp only
  have coord : (calls (indexSite p)).actualCall = b.entry + BitVec.ofNat 64 (Call.lookup.offset p) :=
    Call.lookup.atCall linked placed bound
  rw [setup,call,resume,coord]
  let e := (callSite (indexSite p)).edge
  let d := Call.lookup.offset p - e.setup.length
  let span := e.setup ++ e.call ++ e.resume
  have eq : b.entry + BitVec.ofNat 64 (Call.lookup.offset p) - BitVec.ofNat 64 e.setup.length =
      b.entry + BitVec.ofNat 64 d := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    dsimp only [d,e]
    cases p <;> rfl
  rw [eq]
  obtain ⟨fit,pos,piece⟩ := index_window p
  have area : inside (b.code p) (b.entry + BitVec.ofNat 64 d) span.length :=
    inside_offset g.code fit pos
  refine ⟨subvalid g.code area,permission _ _ area,?_,text.part fit piece⟩
  intro v dst src
  exact g.separateReads (b.stack p) (by simp [Buffers.exclusive]) (b.code p) (by simp) v
    (submem (scratchStack p b) (submem g.indexCells.2.1 dst)) (submem area src)

end Geometry
end Quic.StreamOut.Registered
