import Proofs.QuicOnOpenStreamX86Pack

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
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

theorem create_loaded (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.X86_64.Loaded a.calls.create (child e k active) := by
  let d := child e k active
  have g := e.geometry
  have f := k.held.frame
  have eq : Quic.StreamNew.X86_64.buffers d = a.b.newBuffers os.profile := child_buffers e k active
  have geometry : StreamNew.Registered.Geometry os.profile (Quic.StreamNew.X86_64.buffers d) := by
    rw [eq]; exact g.newGeo
  have ret := (return_sites e.link e.located e.incoming.1).2
  have alloc : d.calls.alloc.actualEntry = a.b.alloc := e.located.alloc.symm
  have conn : d.calls.conn.actualEntry = a.b.connIndex := e.located.connIndex.symm
  have idx : d.calls.index.actualEntry = a.b.streamIndex := e.located.streamIndex.symm
  have code := e.located.create.symm
  have stack := g.child_aligned
  have nested : StreamNew.Registered.Resolved a.calls.create d.calls := e.link.nested
  change Quic.StreamNew.X86_64.Loaded a.calls.create d

  have image := Framed.text e f
  refine ⟨rfl,k.pc.trans e.located.create,k.held.live,nested,?_,?_,?_,?_,?_,?_,geometry,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
      rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
      exact image.wrapper
    apply g.creation e.link e.located e.incoming.1 im
    intro v n h i hi
    exact (e.executable _ ⟨_,by simp [Buffers.images],offset_in g.code h hi⟩).1
  · rw [eq]; exact ret
  · rw [code]; exact image.create
  · rw [alloc]; exact image.allocation
  · rw [conn]; exact image.connImage
  · rw [idx]; exact image.indexImage
  · change s.regs.rsp.toNat % 16 = 8
    rw [k.sp]
    cases os <;> exact stack
  · exact (congrArg Prod.fst k.held.ambient).trans e.direction
  · rw [eq]
    exact fun r hr v hv => e.executable v ⟨r,new_live hr,hv⟩
  · change canonical (continuation a.calls.create) = true
    rw [← ret]
    exact (e.executable _ ⟨_,by simp [Buffers.images],g.creationRet⟩).2
  · rw [eq]
    intro v h
    rcases h with ram|req|st
    · exact e.readable v (.inr (.inl ram))
    · exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack g.request.1) req))))
    · exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack g.newStack) st))))
  · rw [eq]
    intro v h
    rcases h with ram|st
    · exact e.writable v (.inl ram)
    · exact e.writable v (.inr (.inr (submem g.createWrite st)))

end Quic.OnOpenStream.X86_64
