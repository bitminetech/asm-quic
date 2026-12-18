import Proofs.QuicOnStreamFrameBridge
import Expected.QuicOnStreamFrameARM64Lease
import Proofs.QuicOnStreamFrameARM64SegmentCall

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)
variable {m : Bytes}

theorem Inserting.immutable (e : Loaded load a) (c : Inserting a m s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Inserting.linked (e : Loaded load a) (k : Inserting a m s) :
    SegmentAdd.Registered.callerBinding a.calls.segment (a.b.segment os.profile) s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  apply segmentBinding e.geometry e.located e.link e.incoming.1
  · exact (k.frame.text e).linked
  · intro v n h
    rw [MemoryFrame.executable k.frame]
    exact e.executable _ List.mem_cons_self _ _ h


theorem frozenWord {before after : Memory} (pc : Address)
    (same : ∀ i < 4, after.read8 (pc+BitVec.ofNat 64 i) = before.read8 (pc+BitVec.ofNat 64 i))
    (perm : ∀ v, after.perm v = before.perm v) :
    after.canExec pc 4 = before.canExec pc 4 ∧ after.read32 pc = before.read32 pc := by
  constructor
  · simp only [Memory.canExec,Memory.allPerm,perm]
  · simp only [Memory.read32,same 3 (by decide),same 2 (by decide),same 1 (by decide),same 0 (by decide)]

theorem segmentText (e : Loaded load a) (lease : SegmentLease a) (k : Inserting a m s)
    (u : Memory) (same : SegmentAdd.Registered.Immutable os.profile (a.b.segment os.profile)
      u.read8 s.mem.read8) (perm : ∀ v, u.perm v = s.mem.perm v) :
    Quic.SegmentAdd.ARM64.HasImage a.b.segmentEntry u ∧
    SegmentAdd.Registered.readsImage u.read8 a.b.segmentEntry (SegmentAdd.Registered.fetchImage os.profile) ∧
    Quic.HeapAlloc.ARM64.HasImage a.b.heapEntry u := by
  have txt := lease s (k.immutable e) (MemoryFrame.perm k.frame)
  have wrapper := txt.wrapperImage
  have linked := txt.linked
  have heap := txt.calleeImage
  rw [← e.located.segment] at wrapper linked
  rw [← e.located.heap] at heap
  have g := segmentGeometry e.geometry
  have hcode : (a.b.segment os.profile).code os.profile ∈ (a.b.segment os.profile).images os.profile :=
    List.mem_cons_self
  have hheap : (a.b.segment os.profile).allocCode os.profile ∈ (a.b.segment os.profile).images os.profile :=
    by simp [SegmentAdd.Registered.Buffers.images]
  have code := g.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcode)))))
  have alloc := g.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hheap)))))
  have read (i : Nat) (hi : i < (SegmentAdd.Registered.fetchImage os.profile).length) :
      u.read8 (a.b.segmentEntry+BitVec.ofNat 64 i) = s.mem.read8 (a.b.segmentEntry+BitVec.ofNat 64 i) :=
    same _ ⟨_,hcode,offset_in code (a := a.b.segmentEntry) (w := (SegmentAdd.Registered.fetchImage os.profile).length)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ hi⟩
  refine ⟨?_,fun i hi => (read i hi).trans (linked i hi),?_⟩
  · intro i
    obtain ⟨align,exec,word⟩ := wrapper i
    have eq := frozenWord (before := s.mem) (after := u) (a.b.segmentEntry+BitVec.ofNat 64 (4*i.val)) (by
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      have sz : 4 * Quic.SegmentAdd.ARM64.words.length = (SegmentAdd.Registered.fetchImage os.profile).length := by cases os <;> decide +kernel
      have := i.isLt
      exact same _ ⟨_,hcode,offset_in code (a := a.b.segmentEntry) (w := (SegmentAdd.Registered.fetchImage os.profile).length)
        ⟨Nat.le_refl _,Nat.le_refl _⟩ (by omega)⟩) perm
    exact ⟨align,eq.1.trans exec,eq.2.trans word⟩
  · intro i
    obtain ⟨align,exec,word⟩ := heap i
    have eq := frozenWord (before := s.mem) (after := u) (a.b.heapEntry+BitVec.ofNat 64 (4*i.val)) (by
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      have sz : 4 * Quic.HeapAlloc.ARM64.words.length = SegmentAdd.Registered.allocatorSize os.profile := by cases os <;> decide +kernel
      have := i.isLt
      exact same _ ⟨_,hheap,offset_in alloc (a := a.b.heapEntry) (w := SegmentAdd.Registered.allocatorSize os.profile)
        ⟨Nat.le_refl _,Nat.le_refl _⟩ (by omega)⟩) perm
    exact ⟨align,eq.1.trans exec,eq.2.trans word⟩

end Quic.OnStreamFrame.ARM64
