import Proofs.QuicFramesOutPendingLayout

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.Expected.AppPending.Baseline (Public PublicSlot PublicConnection Arguments publicInputs)
open Quic.Expected.AppPending (read64 slotAddress)
open Quic.AppFrames.Registered (head entry)
variable {w : Word} {r : Address}



open Quic.Expected.AppPending.Baseline (codeRegion stackRegion continuationRegion imageExtent returnWidth
  linkedEntry linkedCalls)
set_option maxHeartbeats 2000000

def pendingText (p : Profile) (b : Buffers) : Region := ⟨b.child .pending,imageExtent p⟩

structure PendingText (p : Profile) (b : Buffers) : Prop where
  valid : (pendingText p b).Valid
  fixed : ∀ v, (pendingText p b).Contains v → untouched p b v
  separate : (pendingText p b).Disjoint (b.code p)

theorem pendingLink {l : Put24.Contract.Load p} {calls : Calls p} (bind : Resolved l calls) :
    (calls (Call.pending.index p)).linkedEntry = linkedEntry p ∧
    (calls (Call.pending.index p)).linkedCall ∈ linkedCalls p := by
  obtain ⟨entry,site,_⟩ := bind (Call.pending.index p)
  rw [entry,site]
  cases p <;> decide +kernel

theorem Geometry.pendingReturn (g : Geometry p b)
    (ret : r = b.entry + BitVec.ofNat 64 (Call.pending.next p)) :
    inside (b.code p) r (returnWidth p) := by
  rw [ret]
  exact inside_offset g.code
    (show Call.pending.next p + returnWidth p ≤ (fetchImage p).length by cases p <;> decide +kernel)
    (by cases p <;> decide)

theorem Geometry.sharedApart (g : Geometry p b) {i j : Nat} (hi : i ≤ 88) (hj : j ≤ 88)
    (sep : j+8 ≤ i) : (Region.mk (scratchAt p b i) 8).Disjoint ⟨scratchAt p b j,8⟩ := by
  intro v left right
  simp only [Region.Contains,g.sharedNat hi,g.sharedNat hj] at left right
  omega

theorem Geometry.sharedBelow (g : Geometry p b) {i : Nat} (hi : i ≤ 88) :
    (Region.mk (scratchAt p b i) 8).Disjoint ⟨childSP p b,p.stack⟩ := by
  intro v left right
  have bound := g.below
  have := g.fp_nat
  unfold writable depth at bound
  simp only [Region.Contains,g.sharedNat hi,childSP,g.nested_sp] at left right
  omega

theorem Geometry.pendingSeparate (g : Geometry p b) (code : PendingText p b)
    (ret : r = b.entry + BitVec.ofNat 64 (Call.pending.next p))
    (region : Region) (hit : region ∈ [b.state,⟨scratchAt p b 0,8⟩,⟨scratchAt p b 8,8⟩,
      pendingText p b,⟨childSP p b,p.stack⟩,⟨r,returnWidth p⟩]) :
    (Region.mk (scratchAt p b 16) 8).Disjoint region := by
  have out := g.sharedWord (i := 16) (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · intro v h k
    exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) _ k
      (submem (Geometry.scratchStack p b) (submem out h))
  · exact g.sharedApart (by decide) (by decide) (by decide)
  · exact g.sharedApart (by decide) (by decide) (by decide)
  · exact fun v h k => (code.fixed v k).2.2.2.2 (submem out h)
  · exact g.sharedBelow (by decide)
  · exact fun _ h k => (g.codeProtected (submem (g.pendingReturn ret) k)).2.2.2.2 (submem out h)

theorem Geometry.pendingGeometry (g : Geometry p b) (code : PendingText p b)
    (ret : r = b.entry + BitVec.ofNat 64 (Call.pending.next p)) (w : Word) :
    Expected.AppPending.Baseline.Geometry p (pendingKey p b r w) := by
  have ok (i : Nat) (hi : i ≤ 88) : (Region.mk (scratchAt p b i) 8).Valid :=
    subvalid g.scratch (g.sharedWord hi)
  refine ⟨g.state,ok 0 (by decide),ok 8 (by decide),ok 16 (by decide),code.valid,
    subvalid g.scratch g.nestedSlot,subvalid g.code (g.pendingReturn ret),?_,
    fun loc hit => g.pendingLayout loc hit,?_,?_,indexUnique b.slots g.unique,
    g.pendingSeparate code ret,fun _ h k => code.separate _ h (submem (g.pendingReturn ret) k)⟩
  · intro v hv
    change v ∈ [b.arena,scratchAt p b 0,scratchAt p b 8,scratchAt p b 16] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact g.aligned _ (by simp)
    all_goals exact g.sharedAlign (by decide) (by decide)
  · change (BitVec.ofNat 64 b.connOffset).toNat + 2520 ≤ b.q.arena
    rw [g.connSmall]
    exact Nat.le_trans g.conn g.tableEnd
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    change (BitVec.ofNat 64 b.table).toNat + (pendingIndex x).toNat * 352 + 352 ≤ b.q.arena
    rw [g.tableSmall,pendingIndex_nat]
    exact g.streamEnd hx

end Quic.FramesOut.Registered
