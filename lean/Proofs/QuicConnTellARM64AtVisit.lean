import Proofs.QuicConnTellARM64VisitRun

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc.Registered (offset_in)
variable {z : VisitLinks os.profile} {prior : List Nat} {x : Stream} {xs : List Stream}
    {q : Request} {c : Cursor} {tx : Nat → List Nat} {m : Bytes} {slots : List (Nat × Address)}

structure AtVisit (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  pc : s.pc = a.b.child .streamTell
  sp : s.sp = childSP os.profile a.b
  link : reg s 30 = visitReturn a.calls
  arena : reg s 0 = a.b.arena
  request : reg s 1 = (scratchAt os.profile a.b 16)
  actions : reg s 2 = a.b.actions
  freed : reg s 3 = (scratchAt os.profile a.b 40)
  live : s.status = .Running

theorem VisitArgs.start (h : VisitArgs a s) (e : Loaded l a) :
    let u := invoke a.b .visit s
    Launched a m slots .visit u → AtVisit a u := by
  intro u k
  have ret := k.link
  rw [resume_eq e] at ret
  exact ⟨k.frame,k.pc,k.sp,ret,h.arena,h.request,h.actions,h.freed,k.live⟩

theorem AtVisit.fixed (k : AtVisit a s) : visitFixed a s :=
  ⟨fun v h => MemoryFrame.outside k.frame v h.notWritable,MemoryFrame.perm k.frame⟩

theorem AtVisit.binding (k : AtVisit a s) (e : Loaded l a) :
    StreamTell.Registered.callerBinding (a.calls (visitSite os.profile)) (z.args a.b a.calls prior x xs)
      s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  have full := (k.frame.text e).linked
  refine e.located.visitBinding e.link e.incoming.1 e.geometry full ?_ e.geometry.visitorStack
    (e.geometry.frameWord (visitFit _) (by decide))
  exact fun v n h => (MemoryFrame.executable k.frame v n).trans (e.executable v n h)

theorem AtVisit.admit (k : AtVisit a s) (e : Loaded l a) (image : VisitImage a z)
    (src : Walking a.b (bytes s.mem) q c prior (x::xs) tx) (stage : Staged os.profile a.b (bytes s.mem) q c x) :
    StreamTell.ARM64.Loaded (a.calls (visitSite os.profile)) (visitInput a z s prior x xs (tx x.index)) := by
  have g := e.geometry
  have ret := e.located.visitPC e.link e.incoming.1 g
  have place := image.span.location e.located (prior := prior) (x := x) (xs := xs)
  have geo := src.visitGeometry g image.span ret
  refine ⟨rfl,image.span.linked,place,geo,k.pc,k.live,k.sp,?_,k.arena,k.request,k.freed,k.actions,
    ⟨stage.input src.pending src.valid⟩,k.binding e,image.text _ _ _ _ _ k.fixed,?_,?_,?_⟩
  · exact k.link
  · exact fun v n h => (MemoryFrame.executable k.frame _ _).trans (image.executable v n h)
  · exact fun _ _ hit => k.frame.read e _ _ (g.visitRead (z := z) (calls := a.calls)
      (prior := prior) (x := x) (xs := xs) hit)
  · exact fun _ _ hit => k.frame.write e _ _ (g.visitWrite (z := z) (calls := a.calls)
      (prior := prior) (x := x) (xs := xs) hit)

end Quic.ConnTell.ARM64
