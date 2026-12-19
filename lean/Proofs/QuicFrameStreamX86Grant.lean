import Proofs.QuicFrameStreamInner
import Proofs.QuicFrameStreamX86SameRun

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.StreamFree.Registered (subinside)
variable {h : Header}

def snapshot (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  staged e.geometry k.answer k.view k.words o

def nested (e : Loaded load a) (o : Owned a.input) (k : Looking a h s) :=
  invoke a s h (snapshot e o k).resources

theorem Looking.immutable (e : Loaded load a) (c : Looking a h s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v live
  have h := e.geometry.codeProtected live
  exact c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.linked (e : Loaded load a) (k : Looking a h s) :
    OnStreamFrame.Registered.callerBinding a.calls.receiver a.b.inner s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  apply receiverBinding e.geometry e.located e.link e.incoming.1
  · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (k.frame.text e).wrapper
  · intro v n h i hi
    exact (e.executable _ ⟨_, List.mem_cons_self, Quic.HeapAlloc.Registered.offset_in e.geometry.code h hi⟩).1

theorem ready (e : Loaded load a) (lease : Lease a) (o : Owned a.input) (k : Looking a h s) :
    (Quic.OnStreamFrame.X86_64.machine os).loaded a.calls.receiver ⟨nested e o k,(snapshot e o k).owned⟩ := by
  have g := e.geometry
  have link := k.link
  rw [k.sp,← g.receiverStack] at link
  refine ⟨?_,lease.nested s (k.immutable e) h (snapshot e o k).resources⟩
  refine ⟨rfl,e.link.inner,⟨e.located.receiver.entry,e.located.receiver.peer,
    e.located.receiver.segment,e.located.receiver.heap,e.located.receiver.limits,
    e.located.receiver.resume,e.located.receiver.returning⟩,receiverGeometry g k.answer,k.pc,k.live,
    k.sp.trans g.receiverStack.symm,link,k.arg,k.payload,k.dest,k.req,?_,k.linked e,
    lease.text s (k.immutable e) h (snapshot e o k).resources,?_,?_,?_,?_⟩
  · exact (congrArg Prod.fst k.ambient).trans e.direction
  · rintro v ⟨r,hr,live⟩
    exact e.executable _ ⟨r,receiverLive hr,live⟩
  · rw [show (nested e o k).b.ret = a.b.resume os.profile from g.receiverReturn]
    exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,receiverInside g⟩).2
  · intro v sub
    apply e.readable
    rcases sub with inp|arena|stk|out|data
    · exact .inr (.inr (.inl (submem (inInput g) inp)))
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (submem g.innerStack stk)))
    · exact .inr (.inr (.inr (.inl out)))
    · exact .inr (.inr (.inr (.inr (dataMem g k.answer data))))
  · intro v sub
    exact e.writable _ (sub.imp id (fun w => w.imp id (fun st => submem g.innerScratch st)))

end Quic.FrameStream.X86_64
