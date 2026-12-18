import Proofs.QuicOnMaxStreamDataARM64Issue
import Expected.QuicOnMaxStreamDataARM64Children


namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)

def nested (e : Loaded load a) (k : Looking a s) :=
  invoke a s (borrow k.view e.geometry a.input)


theorem Looking.immutable (e : Loaded load a) (c : Looking a s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.frozen (e : Loaded load a) (k : Looking a s) :
    PeerStream.Registered.Immutable os.profile a.b.peer s.mem.read8 a.initial.mem.read8 := by
  rintro v ⟨r,hr,h⟩
  exact k.immutable e v ⟨r,peerLive hr,h⟩

theorem Looking.linked (e : Loaded load a) (k : Looking a s) :
    PeerStream.Registered.callerBinding a.calls.peer a.b.peer s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  apply peerBinding e.geometry e.located e.link e.incoming.1
  · exact (k.frame.text e).linked
  · intro v n h
    rw [MemoryFrame.executable k.frame]
    exact e.executable _ List.mem_cons_self _ _ h

theorem ready (e : Loaded load a) (lease : Lease a) (k : Looking a s) :
    Quic.PeerStream.ARM64.Loaded a.calls.peer (nested e k) ∧
    Quic.PeerStream.ARM64.LookupLease (nested e k) ∧
    Quic.PeerStream.ARM64.CreateLease (nested e k) := by
  have frozen := k.frozen e
  have g := e.geometry
  have text : ∀ m : Memory, PeerStream.Registered.Immutable os.profile a.b.peer
      m.read8 s.mem.read8 → (∀ v, m.perm v = s.mem.perm v) →
      Quic.PeerStream.ARM64.Text (nested e k) m :=
    fun m h p =>
      let txt := lease.text m (fun v live => (h v live).trans (frozen v live)) (fun v => (p v).trans (MemoryFrame.perm k.frame v))
      ⟨txt.wrapper,txt.linked⟩
  refine ⟨?_,⟨?_⟩,⟨?_,lease.create.heap⟩⟩
  · refine ⟨rfl,e.link.inner,e.located.peer,peerGeometry g e.located,k.pc,k.live,
      k.sp.trans g.peerStack.symm,k.link,k.arg,k.dest,k.req,k.linked e,text,?_,?_,?_⟩
    · intro r h v n sub
      change s.mem.canExec v n = true
      rw [MemoryFrame.executable k.frame]
      exact e.executable _ (peerLive h) v n sub
    · intro v n h
      apply Framed.read e k.frame
      rcases h with inp|arena|stk
      · exact .inl (subinside (inInput a.b) inp)
      · exact .inr (.inl arena)
      · exact .inr (.inr (.inl (subinside g.innerStack stk)))
    · intro v n h
      apply Framed.write e k.frame
      exact h.imp id (fun w => w.imp id (fun st => subinside g.innerScratch st))
  · exact fun m h p => lease.lookup.text m (fun v live => (h v live).trans (frozen v live))
      (fun v => (p v).trans (MemoryFrame.perm k.frame v))
  · exact fun m h p =>
      let txt := lease.create.text m (fun v live => (h v live).trans (frozen v live))
        (fun v => (p v).trans (MemoryFrame.perm k.frame v))
      ⟨txt.create,txt.allocation,txt.connImage,txt.indexImage⟩

end Quic.OnMaxStreamData.ARM64
