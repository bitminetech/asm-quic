import Expected.QuicPeerStreamX86CreateLease
import Proofs.QuicPeerStreamX86Pack

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (offset_in)

theorem create_return (e : Loaded load a) :
    a.b.createRet os.profile = StreamNew.Registered.continuation a.calls.create := by
  rw [create_link e]
  cases os <;> rfl

theorem Creating.immutable (e : Loaded load a) (c : Creating a m i s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v live
  have h := e.geometry.codeProtected live
  exact c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem create_loaded (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i) :
    Quic.StreamNew.X86_64.Loaded a.calls.create (child e k res) := by
  let d := child e k res
  have g := e.geometry
  have f := k.frame
  have eq : Quic.StreamNew.X86_64.buffers d = a.b.inner os.profile := child_buffers e k res
  have geometry : StreamNew.Registered.Geometry os.profile (Quic.StreamNew.X86_64.buffers d) := by
    rw [eq]; exact createGeometry g
  have ret := create_return e
  have alloc : d.calls.alloc.actualEntry = a.b.alloc := e.located.alloc.symm
  have conn : d.calls.conn.actualEntry = a.b.conn := e.located.conn.symm
  have idx : d.calls.index.actualEntry = a.b.index := e.located.index.symm
  have code := e.located.create.symm
  have stack := g.child_aligned
  have nested : StreamNew.Registered.Resolved a.calls.create d.calls := e.link.inner
  change Quic.StreamNew.X86_64.Loaded a.calls.create d

  have image := grant.text _ (k.immutable e)
  refine ⟨rfl,k.pc.trans e.located.create,k.live,nested,?_,?_,?_,?_,?_,?_,geometry,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
      rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
      exact (f.text e).wrapper
    apply createBinding g e.located e.link e.incoming.1 im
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
  · exact (congrArg Prod.fst k.ambient).trans e.direction
  · rw [eq]
    exact fun r hr v hv => e.executable v ⟨r,new_live hr,hv⟩
  · change canonical (StreamNew.Registered.continuation a.calls.create) = true
    rw [← ret]
    exact (e.executable _ ⟨_,by simp [Buffers.images],createInside g⟩).2
  · rw [eq]
    intro v h
    rcases h with ram|req|st
    · exact e.readable v (.inr (.inl ram))
    · exact e.readable v (.inr (.inr (submem (localInside g) req)))
    · exact e.readable v (.inr (.inr (submem g.innerStack st)))
  · rw [eq]
    intro v h
    rcases h with ram|st
    · exact e.writable v (.inr (.inl ram))
    · exact e.writable v (.inr (.inr (submem g.createWrite st)))

end Quic.PeerStream.X86_64
