import Proofs.QuicOnOpenStreamARM64Pack

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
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

theorem create_loaded (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.ARM64.Loaded a.calls.create (child e k active) := by
  let d := child e k active
  have g := e.geometry
  have f := k.held.frame
  have eq : Quic.StreamNew.ARM64.buffers d = a.b.newBuffers os.profile := child_buffers e k active
  have geometry : StreamNew.Registered.Geometry os.profile (Quic.StreamNew.ARM64.buffers d) := by
    rw [eq]; exact g.newGeo
  have ret := (return_sites e.link e.located e.incoming.1).2
  have alloc : d.calls.alloc.actualEntry = a.b.alloc := e.located.alloc.symm
  have conn : d.calls.conn.actualEntry = a.b.connIndex := e.located.connIndex.symm
  have idx : d.calls.index.actualEntry = a.b.streamIndex := e.located.streamIndex.symm
  have code := e.located.create.symm
  have stack := g.child_aligned
  have nested : StreamNew.Registered.Resolved a.calls.create d.calls := e.link.nested
  change Quic.StreamNew.ARM64.Loaded a.calls.create d

  have image := Framed.text e f
  refine ⟨rfl,k.pc.trans e.located.create,k.held.live,nested,?_,?_,?_,?_,?_,?_,?_,geometry,?_,?_,?_⟩
  · rw [eq]
    exact g.creation e.link e.located e.incoming.1 (wrapper_bytes e f) (fun v n h =>
      (MemoryFrame.executable f _ _).trans (e.executable _ (by simp [Buffers.images]) v n h))
  · change reg s 30 = continuation a.calls.create
    erw [← ret,k.link]
    cases os <;> rfl
  · rw [code]; exact image.create
  · rw [alloc]; exact image.allocation
  · rw [conn]; exact image.connImage
  · rw [idx]; exact image.indexImage
  · rw [eq]
    intro v n h
    exact (MemoryFrame.executable f _ _).trans
      (e.executable _ (new_live (by simp [StreamNew.Registered.Buffers.images])) v n h)
  · change s.sp.toNat % 16 = 0
    rw [k.held.sp,frame_eq _ os]
    exact g.fp_aligned
  · rw [eq]
    intro v n h
    rcases g.createRead h with ram|st
    · exact f.read e _ _ (.inr (.inl ram))
    · exact f.read e _ _ (.inr (.inr (.inr st)))
  · rw [eq]
    intro v n h
    rcases h with ram|st
    · exact f.write e _ _ (.inl ram)
    · exact f.write e _ _ (.inr (.inr (subinside g.createWrite st)))

end Quic.OnOpenStream.ARM64
