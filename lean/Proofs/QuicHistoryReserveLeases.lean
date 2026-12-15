import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveBranch

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

variable {read : Address → BitVec 8}

theorem argBounds (p : Profile) :
    p.stack ≤ argumentOffset p ∧ argumentOffset p + 24 ≤ stackLimit p ∧
    argumentOffset p % 8 = 0 := by cases p <;> decide

theorem allocLeases (image : Slice d .alloc d.allocLoad read) :
    HeapAlloc.Registered.Leases d.allocBuffers (allocSize p) p.stack := by
  have a := argBounds p
  have rq : Within d.allocBuffers.requestRegion (d.b.stack p) :=
    slotWithin d (i := argumentOffset p) (by omega)
  have pl : Within d.allocBuffers.payloadRegion (d.b.stack p) :=
    slotWithin d (i := argumentOffset p+8) (by omega)
  have text := d.valid.loaded _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self : d.b.allocText p ∈ _)))
  have sep := d.valid.separated.2.1
  have st := childWithin d
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨d.valid.state,rq.valid d.valid.frame,pl.valid d.valid.frame,text.1,st.valid d.valid.frame⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨d.valid.aligned.1,slotAlign d (i := argumentOffset p) (by omega) a.2.2,
      slotAlign d (i := argumentOffset p+8) (by omega) (by omega)⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rq.right sep,pl.right sep,text.2.1,st.right sep⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨fun x y z => slotBefore d (i := argumentOffset p) (j := argumentOffset p+8)
      (w := 8) (by omega) (by omega) x z y,pl.left text.2.2.2.1,
      slotApart d (i := argumentOffset p+8) (by omega) (by omega)⟩
  · exact (List.pairwise_cons.mp d.valid.distinct).1 _ List.mem_cons_self _ image.resume

theorem freeLeases (image : Slice d .free d.freeLoad read) :
    HeapFree.Registered.Leases d.freeBuffers (freeSize p) p.stack := by
  have a := argBounds p
  have off : Within d.freeBuffers.offsetRegion (d.b.stack p) :=
    slotWithin d (i := argumentOffset p+16) (by omega)
  have text := d.valid.loaded _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self : d.b.freeText p ∈ _))))
  have sep := d.valid.separated.2.1
  have st := childWithin d
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨d.valid.state,off.valid d.valid.frame,text.1,st.valid d.valid.frame⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨d.valid.aligned.1,slotAlign d (i := argumentOffset p+16) (by omega) (by omega)⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨off.right sep,text.2.1,st.right sep⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨off.left text.2.2.2.1,slotApart d (i := argumentOffset p+16) (by omega) (by omega)⟩
  · exact (List.pairwise_cons.mp d.valid.distinct).1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ image.resume

theorem allocLink (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    {now : Address → BitVec 8} (image : Holds now (d.b.code p) (text p)) :
    HeapAlloc.Registered.Leases d.allocBuffers (allocSize p) p.stack ∧
    HeapAlloc.Registered.Linked d.allocLoad d.allocBuffers now := by
  have a := argBounds p
  have part := extractFragment (d := d) h h.allocation image
  have pl := slotWithin d (i := argumentOffset p+8) (by omega)
  exact ⟨allocLeases part,allocEdge p,allocatorRegistered p,h.allocation.2.1,h.allocation.1,
    rfl,part.valid,part.ram,pl.left part.stack,part.bytes⟩

theorem freeLink (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    {now : Address → BitVec 8} (image : Holds now (d.b.code p) (text p)) :
    HeapFree.Registered.Leases d.freeBuffers (freeSize p) p.stack ∧
    HeapFree.Registered.Linked d.freeLoad d.freeBuffers now := by
  have a := argBounds p
  have part := extractFragment (d := d) h h.release image
  have off := slotWithin d (i := argumentOffset p+16) (by omega)
  exact ⟨freeLeases part,freeEdge p,releaseRegistered p,h.release.2.1,h.release.1,
    rfl,part.valid,part.ram,off.left part.stack,part.bytes⟩


end Quic.HistoryReserve.Registered
