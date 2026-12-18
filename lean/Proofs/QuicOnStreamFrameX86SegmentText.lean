import Proofs.QuicOnStreamFrameBridge
import Expected.QuicOnStreamFrameX86Lease
import Proofs.QuicOnStreamFrameX86SegmentCall

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)
variable {m : Bytes}

theorem Inserting.immutable (e : Loaded load a) (c : Inserting a m s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v live
  have h := e.geometry.codeProtected live
  exact c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Inserting.linked (e : Loaded load a) (k : Inserting a m s) :
    SegmentAdd.Registered.callerBinding a.calls.segment (a.b.segment os.profile) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  apply segmentBinding e.geometry e.located e.link e.incoming.1
  · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (k.frame.text e).wrapper
  · intro v n h i hi
    exact (e.executable _ ⟨_, List.mem_cons_self, Quic.HeapAlloc.Registered.offset_in e.geometry.code h hi⟩).1


theorem segmentText (e : Loaded load a) (lease : SegmentLease a) (k : Inserting a m s)
    (u : Mem) (same : SegmentAdd.Registered.Immutable os.profile (a.b.segment os.profile)
      u.read s.mem.read) :
    SegmentAdd.Registered.readsImage u.read a.b.segmentEntry SegmentAdd.Registered.x86Image ∧
    Quic.HeapAlloc.X86_64.HasImage a.b.heapEntry u := by
  have txt := lease s (k.immutable e)
  have wrapper := txt.wrapperImage
  have heap := txt.calleeImage
  rw [← e.located.segment] at wrapper
  rw [← e.located.heap] at heap
  have g := segmentGeometry e.geometry
  constructor
  · intro i hi
    have image : (a.b.segment os.profile).code os.profile ∈ (a.b.segment os.profile).images os.profile :=
      by simp [SegmentAdd.Registered.Buffers.images]
    have valid := g.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ image)))))
    have sz : SegmentAdd.Registered.x86Image.length = (SegmentAdd.Registered.fetchImage os.profile).length := by cases os <;> decide +kernel
    have eq := same _ ⟨_,image,offset_in valid (a := a.b.segmentEntry) (w := (SegmentAdd.Registered.fetchImage os.profile).length)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [← sz]; exact hi)⟩
    exact eq.trans (wrapper i hi)
  · intro i hi
    have image : (a.b.segment os.profile).allocCode os.profile ∈ (a.b.segment os.profile).images os.profile :=
      by simp [SegmentAdd.Registered.Buffers.images]
    have valid := g.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ image)))))
    have sz : Quic.HeapAlloc.X86_64.image.length = SegmentAdd.Registered.allocatorSize os.profile := by cases os <;> decide +kernel
    have eq := same _ ⟨_,image,offset_in valid (a := a.b.heapEntry) (w := SegmentAdd.Registered.allocatorSize os.profile)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [← sz]; exact hi)⟩
    exact eq.trans (heap i hi)

end Quic.OnStreamFrame.X86_64
