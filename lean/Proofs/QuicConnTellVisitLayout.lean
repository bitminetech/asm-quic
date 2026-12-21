import Proofs.QuicConnTellVisitWindow
import Proofs.QuicConnTellLookupSlot

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside)
variable {z : VisitLinks p} {calls : Calls p} {load : Load p}
    {v : Address} {n : Nat}

theorem visitArgsFit (p : Profile) : sharedOffset p + 16 + 24 ≤ frame p := by cases p <;> decide

theorem Geometry.visitRead (g : Geometry p b)
    (a : StreamTell.Registered.reads p (z.args b calls prior x xs) v n) : reads p b v n := by
  rcases a with state|args|list|stack
  · exact .inl state
  · exact .inr (.inr (.inr (.inr (subinside (g.frameRead (visitArgsFit p) (by decide)) args))))
  · exact .inr (.inr (.inr (.inl list)))
  · exact .inr (.inr (.inr (.inr (subinside (Geometry.scratchStack p b)
      (subinside (g.visitorStack (ret := visitReturn calls) (child := z.child)
        (prior := prior) (x := x) (xs := xs)) stack)))))

theorem Geometry.visitWrite (g : Geometry p b)
    (a : StreamTell.Registered.writes p (z.args b calls prior x xs) v n) : writes p b v n := by
  rcases a with state|list|out|stack
  · exact .inl state
  · exact .inr (.inl list)
  · exact .inr (.inr (subinside (g.frameWord (visitFit p) (by decide)) out))
  · refine .inr (.inr (subinside (g.visitorStack (ret := visitReturn calls) (child := z.child)
      (prior := prior) (x := x) (xs := xs)) ?_))
    simp only [inside,StreamTell.Registered.Buffers.scratch,VisitLinks.args] at stack ⊢
    omega

theorem Geometry.visitReadable (g : Geometry p b)
    (a : StreamTell.Registered.Readable p (z.args b calls prior x xs) v) : Readable p b v := by
  rcases a with state|args|list|stack
  · exact .inl state
  · exact .inr (.inr (.inr (.inr (submem (g.frameRead (visitArgsFit p) (by decide)) args))))
  · exact .inr (.inr (.inr (.inl list)))
  · exact .inr (.inr (.inr (.inr (submem (Geometry.scratchStack p b)
      (submem (g.visitorStack (ret := visitReturn calls) (child := z.child)
        (prior := prior) (x := x) (xs := xs)) stack)))))

theorem Geometry.visitWritable (g : Geometry p b)
    (a : StreamTell.Registered.Writable p (z.args b calls prior x xs) v) : Writable p b v := by
  rcases a with state|list|out|stack
  · exact .inl state
  · exact .inr (.inl list)
  · exact .inr (.inr (submem (g.frameWord (visitFit p) (by decide)) out))
  · refine .inr (.inr (submem (g.visitorStack (ret := visitReturn calls) (child := z.child)
      (prior := prior) (x := x) (xs := xs)) ?_))
    simp only [Region.Contains,StreamTell.Registered.Buffers.scratch,VisitLinks.args] at stack ⊢
    omega

theorem Geometry.visitStackEnd (g : Geometry p b) :
    ((z.args b calls prior x xs).stackBase p).toNat + (StreamTell.Registered.writable p + p.stack) =
      (b.fp p).toNat := by
  have high := g.below
  unfold writable depth at high
  rw [VisitLinks.args,g.visitorBase,g.child_nat]
  have := g.fp_nat
  unfold depth
  omega

theorem VisitSpan.regions (span : VisitSpan p b calls z) (g : Geometry p b)
    (ret : (b.code p).Contains (visitReturn calls)) :
    let a := z.args b calls prior x xs
    (∀ r ∈ a.regions p, r.Valid) ∧ (a.exclusive p).Pairwise Region.Disjoint ∧
    (∀ r ∈ a.exclusive p, ∀ s ∈ [a.code p,a.args], r.Disjoint s) ∧
    (∀ r ∈ a.regions p, ¬ r.Contains a.ret) := by
  let a := z.args b calls prior x xs
  have stk : inside (b.scratch p) (a.stackBase p) (StreamTell.Registered.writable p+p.stack) := g.visitorStack
  have arg : inside (b.scratch p) a.request 24 := g.frameWord (visitArgsFit p) (by decide)
  have out : inside (b.scratch p) a.freed 8 := g.frameWord (visitFit p) (by decide)
  have data : a.state.Disjoint a.list := (List.pairwise_cons.mp g.apart).1 b.list (by simp)
  have sa : a.state.Disjoint (b.scratch p) :=
    fun v hit h => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v hit
      (submem (Geometry.scratchStack _ _) h)
  have la : a.list.Disjoint (b.scratch p) :=
    fun v hit h => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v hit
      (submem (Geometry.scratchStack _ _) h)
  have sp : (a.stackBase p).toNat + (StreamTell.Registered.writable p+p.stack) = (b.fp p).toNat :=
    g.visitStackEnd
  have argAddr : a.request.toNat = (b.fp p).toNat+(sharedOffset p+16) := g.cellNat (inputFit p)
  have outAddr : a.freed.toNat = (b.fp p).toNat+(sharedOffset p+40) := g.cellNat (visitFit p)
  have os : a.output.Disjoint (a.stack p) := by
    intro v h r
    simp only [Region.Contains,StreamTell.Registered.Buffers.output,StreamTell.Registered.Buffers.stack] at h r
    omega
  have oa : a.output.Disjoint a.args := by
    intro v h r
    simp only [Region.Contains,StreamTell.Registered.Buffers.output,StreamTell.Registered.Buffers.args] at h r
    omega
  have st : (a.stack p).Disjoint a.args := by
    intro v h r
    simp only [Region.Contains,StreamTell.Registered.Buffers.stack,StreamTell.Registered.Buffers.args] at h r
    omega
  have protectedCode : ∀ v, (a.code p).Contains v → untouched p b v := span.protectedData
  have safe : untouched p b a.ret := g.codeProtected ret
  have members : a.regions p = [a.state,a.list,a.output,a.stack p,a.code p,a.args] := rfl
  change (∀ r ∈ a.regions p, r.Valid) ∧ (a.exclusive p).Pairwise Region.Disjoint ∧
    (∀ r ∈ a.exclusive p, ∀ s ∈ [a.code p,a.args], r.Disjoint s) ∧
    (∀ r ∈ a.regions p, ¬ r.Contains a.ret)
  rw [members]
  simp [StreamTell.Registered.Buffers.exclusive,List.forall_mem_cons,List.pairwise_cons]
  exact ⟨⟨g.state,g.list,subvalid g.scratch out,subvalid g.scratch stk,span.valid,subvalid g.scratch arg⟩,
    ⟨⟨data,fun v h r => sa v h (submem out r),fun v h r => sa v h (submem stk r)⟩,
      ⟨fun v h r => la v h (submem out r),fun v h r => la v h (submem stk r)⟩,os⟩,
    ⟨⟨fun v h r => (protectedCode _ r).1 h,fun v h r => sa v h (submem arg r)⟩,
      ⟨fun v h r => (protectedCode _ r).2.1 h,fun v h r => la v h (submem arg r)⟩,
      ⟨fun v h r => (protectedCode _ r).2.2 (submem out h),oa⟩,
      ⟨fun v h r => (protectedCode _ r).2.2 (submem stk h),st⟩⟩,
    ⟨safe.1,safe.2.1,fun h => safe.2.2 (submem out h),fun h => safe.2.2 (submem stk h),
      span.apart _ ret,fun h => safe.2.2 (submem arg h)⟩⟩

theorem Walking.visitGeometry (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (span : VisitSpan p b calls z) (ret : (b.code p).Contains (visitReturn calls)) :
    StreamTell.Registered.Geometry p (z.args b calls prior x xs) := by
  obtain ⟨valid,apart,reads,returns⟩ := span.regions (prior := prior) (x := x) (xs := xs) g ret
  have slot : fixedBytes ≤ b.layout.slot x.index ∧ b.layout.slot x.index+352 ≤ src.heap.start ∧
      b.layout.slot x.index%8 = 0 := src.pending.bounds.slot_fit src.pending.next.1
  have := src.heap.containsHeap
  refine ⟨g.header,g.size,g.extent,g.conn,g.fixed,⟨?_,Nat.le_trans slot.2.1 (show src.heap.start ≤ b.extent by omega)⟩,g.connAlign,slot.2.2,
    ?_,g.nested_aligned,g.visitorBelow,valid,apart,reads,returns,span.childReturns,span.childEntry,span.distinct⟩
  · change b.layout.table ≤ b.layout.slot x.index
    exact Nat.le_add_right _ _
  · simp [List.forall_mem_cons]
    exact ⟨g.aligned _ (by simp [VisitLinks.args,visitor]),g.cellAligned (inputFit _) (by cases p <;> decide),
      g.aligned _ (by simp [VisitLinks.args,visitor]),g.cellAligned (visitFit _) (by cases p <;> decide)⟩

end Quic.ConnTell.Registered
