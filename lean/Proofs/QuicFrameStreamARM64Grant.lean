import Proofs.QuicFrameStreamInner
import Proofs.QuicFrameStreamARM64SameRun

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.StreamFree.Registered (subinside)
variable {h : Header}

def snapshot (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  staged e.geometry k.answer k.view k.words o

def nested (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  invoke a s h (snapshot e o k).resources

theorem Looking.immutable (e : Loaded load a) (c : Looking a h s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.linked (e : Loaded load a) (k : Looking a h s) :
    OnStreamFrame.Registered.callerBinding a.calls.receiver a.b.inner s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  apply receiverBinding e.geometry e.located e.link e.incoming.1
  · exact (k.frame.text e).linked
  · intro v n h
    rw [MemoryFrame.executable k.frame]
    exact e.executable _ List.mem_cons_self _ _ h

theorem ready (e : Loaded load a) (lease : Lease a) (o : Owned a.input) (k : Looking a h s) :
    (Quic.OnStreamFrame.ARM64.machine os).loaded a.calls.receiver ⟨nested e o k,(snapshot e o k).owned⟩ := by
  have g := e.geometry
  refine ⟨?_,lease.nested s (k.immutable e) (MemoryFrame.perm k.frame) h (snapshot e o k).resources⟩
  refine ⟨rfl,e.link.inner,⟨e.located.receiver.entry,e.located.receiver.peer,
    e.located.receiver.segment,e.located.receiver.heap,e.located.receiver.limits,
    e.located.receiver.resume,e.located.receiver.returning⟩,receiverGeometry g k.answer,k.pc,k.live,
    k.sp.trans g.receiverStack.symm,k.link,k.arg,k.payload,k.dest,k.req,k.linked e,
    lease.text s (k.immutable e) (MemoryFrame.perm k.frame) h (snapshot e o k).resources,?_,?_,?_,?_⟩
  · intro r hr v n sub
    change s.mem.canExec v n = true
    rw [MemoryFrame.executable k.frame]
    exact e.executable _ (receiverLive hr) v n sub
  · intro v n sub
    apply Framed.read e k.frame
    rcases sub with inp|arena|stk|out
    · exact .inr (.inr (.inl (subinside (inInput g) inp)))
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (subinside g.innerStack stk)))
    · exact .inr (.inr (.inr out))
  · intro v n sub
    change inside (Region.mk (a.b.receiver h).data (h.skip+h.count)) v n at sub
    by_cases pos : 0 < h.skip+h.count
    · exact MemoryFrame.readable k.frame _ _ (e.payload _ _ (subinside (dataInside g k.answer pos) sub))
    · have zero : n = 0 := by simp only [inside] at sub; omega
      subst n
      rfl
  · intro v n sub
    apply Framed.write e k.frame
    exact sub.imp id (fun w => w.imp id (fun st => subinside g.innerScratch st))

end Quic.FrameStream.ARM64
