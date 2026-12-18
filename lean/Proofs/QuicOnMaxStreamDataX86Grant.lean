import Proofs.QuicOnMaxStreamDataX86Issue
import Expected.QuicOnMaxStreamDataX86Children


namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 350000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (subinside)

def nested (e : Loaded load a) (k : Looking a s) :=
  invoke a s (borrow k.view e.geometry a.input)


theorem Looking.immutable (e : Loaded load a) (c : Looking a s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v live
  have h := e.geometry.codeProtected live
  exact c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.frozen (e : Loaded load a) (k : Looking a s) :
    PeerStream.Registered.Immutable os.profile a.b.peer s.mem.read a.initial.mem.read := by
  rintro v ⟨r,hr,h⟩
  exact k.immutable e v ⟨r,peerLive hr,h⟩

theorem Looking.linked (e : Loaded load a) (k : Looking a s) :
    PeerStream.Registered.callerBinding a.calls.peer a.b.peer s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  apply peerBinding e.geometry e.located e.link e.incoming.1
  · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (k.frame.text e).wrapper
  · intro v n h i hi
    exact (e.executable _ ⟨_, List.mem_cons_self, Quic.HeapAlloc.Registered.offset_in e.geometry.code h hi⟩).1

theorem ready (e : Loaded load a) (lease : Lease a) (k : Looking a s) :
    Quic.PeerStream.X86_64.Loaded a.calls.peer (nested e k) ∧
    Quic.PeerStream.X86_64.LookupLease (nested e k) ∧
    Quic.PeerStream.X86_64.CreateLease (nested e k) := by
  have link := k.link
  rw [k.sp,← e.geometry.peerStack] at link
  have frozen := k.frozen e
  have g := e.geometry
  have text : ∀ m : Mem, PeerStream.Registered.Immutable os.profile a.b.peer
      m.read s.mem.read →
      Quic.PeerStream.X86_64.Text (nested e k) m :=
    fun m h =>
      let txt := lease.text m (fun v live => (h v live).trans (frozen v live))
      ⟨txt.wrapper⟩
  refine ⟨?_,⟨?_⟩,⟨?_,lease.create.heap⟩⟩
  · refine ⟨rfl,e.link.inner,e.located.peer,peerGeometry g e.located,k.pc,k.live,
      k.sp.trans g.peerStack.symm,link,k.arg,k.dest,k.req,?_,k.linked e,text,?_,?_,?_,?_⟩
    · exact (congrArg Prod.fst k.ambient).trans e.direction
    · rintro v ⟨r,h,live⟩
      exact e.executable _ ⟨r,peerLive h,live⟩
    · rw [show (nested e k).b.ret = a.b.resume os.profile from e.located.resume]
      exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,peerInside g⟩).2
    · intro v h
      apply e.readable
      rcases h with inp|arena|stk
      · exact .inl (submem (inInput a.b) inp)
      · exact .inr (.inl arena)
      · exact .inr (.inr (.inl (submem g.innerStack stk)))
    · intro v h
      exact e.writable _ (h.imp id (fun w => w.imp id (fun st => submem g.innerScratch st)))
  · exact fun m h => lease.lookup.text m (fun v live => (h v live).trans (frozen v live))
  · exact fun m h =>
      let txt := lease.create.text m (fun v live => (h v live).trans (frozen v live))
      ⟨txt.create,txt.allocation,txt.connImage,txt.indexImage⟩

end Quic.OnMaxStreamData.X86_64
