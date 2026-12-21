import Proofs.QuicFramesOutPendingOwner
import Proofs.QuicFramesOutBranch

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



open Quic.Expected.AppPending.Baseline (stateReadPlan readPlan connectionReadPlan slotReadPlan
  codeRegion stackRegion continuationRegion imageExtent returnWidth)
set_option maxHeartbeats 2000000

theorem indexUnique (xs : List Slot) (h : (xs.map Slot.index).Nodup) :
    (xs.map pendingIndex).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro hit
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
    have e := congrArg BitVec.toNat eq
    rw [pendingIndex_nat,pendingIndex_nat] at e
    exact h.1 (List.mem_map.mpr ⟨y,hy,UInt32.toNat_inj.mp e⟩)

theorem Geometry.pendingLayout (g : Geometry p b) (loc : Address × Nat)
    (hit : loc ∈ stateReadPlan (pendingKey p b r w)) :
    inside b.state loc.1 loc.2 := by
  change loc ∈ ((b.arena + 928,8) :: connectionReadPlan b.connection) ++
    (b.slots.map pendingIndex).flatMap
      (slotReadPlan ∘ slotAddress (b.arena + BitVec.ofNat 64 b.table)) at hit
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_cons.mp h with rfl | hs
    · exact g.arenaRead (i := 928) (by decide)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact g.connectionRead (i := i) (by simp at hi;omega)
  · obtain ⟨idx,hi,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    rw [Function.comp_apply,pendingPtr,slotReadPlan] at hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact g.streamRead hx (i := i) (by simp at hi;omega)
    · obtain rfl := List.mem_singleton.mp hs
      have h : inside b.state (b.stream x.index+128) 8 := g.streamRead hx (i := 128) (by decide)
      exact ⟨h.1,Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) _) h.2⟩

theorem Geometry.sharedFit (p : Profile) {i : Nat} (hi : i ≤ 88) :
    sharedOffset p + i + 8 ≤ frame p := by
  cases p <;> simp only [sharedOffset,frame] <;> omega

theorem Geometry.sharedWord (g : Geometry p b) {i : Nat} (hi : i ≤ 88) :
    inside (b.scratch p) (scratchAt p b i) 8 :=
  g.frameWord (Geometry.sharedFit p hi) (by decide)

theorem Geometry.sharedAlign (g : Geometry p b) {i : Nat} (hi : i ≤ 88) (al : i%8 = 0) :
    (scratchAt p b i).toNat%8 = 0 :=
  g.cellAlign (Geometry.sharedFit p hi) (by cases p <;> simp only [sharedOffset] <;> omega)

theorem Geometry.sharedNat (g : Geometry p b) {i : Nat} (hi : i ≤ 88) :
    (scratchAt p b i).toNat = (b.fp p).toNat + (sharedOffset p + i) :=
  offset_nat g.frameValid (Geometry.sharedFit p hi) (by decide)

theorem Geometry.nestedSlot (g : Geometry p b) :
    inside (b.scratch p) (childSP p b) p.stack := by
  change (b.stackBase p).toNat ≤ (childSP p b).toNat ∧
    (childSP p b).toNat + p.stack ≤ (b.stackBase p).toNat + writable p
  unfold childSP
  rw [g.nested_sp,g.stack_nat,g.fp_nat]
  have bound := g.below
  unfold writable depth at *
  omega

theorem Geometry.pendingRead (g : Geometry p b) (loc : Address × Nat)
    (hit : loc ∈ readPlan p (pendingKey p b r w)) : reads p b loc.1 loc.2 := by
  have stack (v : Address) (n : Nat) (h : inside (b.scratch p) v n) : reads p b v n :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack p b) h)))
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact stack _ _ (g.sharedWord (i := 0) (by decide))
      · exact stack _ _ (g.sharedWord (i := 8) (by decide))
    · exact .inl (g.pendingLayout loc h)
  · split at h
    next hs =>
      obtain rfl := List.mem_singleton.mp h
      have slot := g.nestedSlot
      rw [hs] at slot
      exact stack _ _ slot
    next => contradiction

end Quic.FramesOut.Registered
