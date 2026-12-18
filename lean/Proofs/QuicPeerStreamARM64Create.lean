import Expected.QuicPeerStreamARM64CreateLease
import Proofs.QuicPeerStreamARM64Pack

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {i : Nat}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)

theorem create_return (e : Loaded load a) :
    a.b.createRet os.profile = StreamNew.Registered.continuation a.calls.create := by
  rw [create_link e]
  cases os <;> rfl

theorem Creating.immutable (e : Loaded load a) (c : Creating a m i s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem create_loaded (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.ARM64.Loaded a.calls.create (child e k res) := by
  let d := child e k res
  have g := e.geometry
  have f := k.frame
  have eq : Quic.StreamNew.ARM64.buffers d = a.b.inner os.profile := child_buffers e k res
  have geometry : StreamNew.Registered.Geometry os.profile (Quic.StreamNew.ARM64.buffers d) := by
    rw [eq]; exact createGeometry g
  have ret := create_return e
  have alloc : d.calls.alloc.actualEntry = a.b.alloc := e.located.alloc.symm
  have conn : d.calls.conn.actualEntry = a.b.conn := e.located.conn.symm
  have idx : d.calls.index.actualEntry = a.b.index := e.located.index.symm
  have code := e.located.create.symm
  have stack := g.child_aligned
  have nested : StreamNew.Registered.Resolved a.calls.create d.calls := e.link.inner
  change Quic.StreamNew.ARM64.Loaded a.calls.create d

  have image := grant.text _ (k.immutable e) (MemoryFrame.perm f)
  refine ⟨rfl,k.pc.trans e.located.create,k.live,nested,?_,?_,?_,?_,?_,?_,?_,geometry,?_,?_,?_⟩
  · rw [eq]
    exact createBinding g e.located e.link e.incoming.1 (f.text e).linked (fun v n h =>
      (MemoryFrame.executable f _ _).trans (e.executable _ (by simp [Buffers.images]) v n h))
  · change reg s 30 = StreamNew.Registered.continuation a.calls.create
    exact k.link.trans ret
  · rw [code]; exact image.create
  · rw [alloc]; exact image.allocation
  · rw [conn]; exact image.connImage
  · rw [idx]; exact image.indexImage
  · rw [eq]
    intro v n h
    exact (MemoryFrame.executable f _ _).trans
      (e.executable _ (new_live (by simp [StreamNew.Registered.Buffers.images])) v n h)
  · change s.sp.toNat % 16 = 0
    rw [k.sp]
    cases os <;> exact stack
  · rw [eq]
    intro v n h
    rcases g.createRead h with ram|st
    · exact f.read e _ _ (.inr (.inl ram))
    · exact f.read e _ _ (.inr (.inr st))
  · rw [eq]
    intro v n h
    rcases h with ram|st
    · exact f.write e _ _ (.inr (.inl ram))
    · exact f.write e _ _ (.inr (.inr (subinside g.createWrite st)))

end Quic.PeerStream.ARM64
