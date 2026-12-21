import Proofs.QuicConnTellX86VisitRun

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

open Quic.TPRead.Registered (readsImage)
open Quic.HeapAlloc.Registered (offset_in)
variable {z : VisitLinks os.profile} {prior : List Nat} {x : Stream} {xs : List Stream}
    {q : Request} {c : Cursor} {tx : Nat → List Nat} {m : Bytes} {slots : List (Nat × Address)}

structure AtVisit (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  pc : s.rip = a.b.child .streamTell
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = visitReturn a.calls
  arena : s.regs.rdi = a.b.arena
  request : s.regs.rsi = (scratchAt os.profile a.b 16)
  actions : s.regs.rdx = a.b.actions
  freed : s.regs.rcx = (scratchAt os.profile a.b 40)
  live : s.ms = none
  direction : s.flags.df = false

theorem VisitArgs.start (h : VisitArgs a s) (e : Loaded l a) :
    let u := invoke a.b .visit s
    Launched a m slots .visit u → AtVisit a u := by
  intro u k
  have ret := k.link
  rw [resume_eq e] at ret
  exact ⟨k.frame,k.pc,k.sp,ret,h.arena,h.request,h.actions,h.freed,k.live,k.direction⟩

theorem AtVisit.fixed (k : AtVisit a s) : visitFixed a s :=
  fun v h => k.frame v h.notWritable

theorem AtVisit.binding (k : AtVisit a s) (e : Loaded l a) :
    StreamTell.Registered.callerBinding (a.calls (visitSite os.profile)) (z.args a.b a.calls prior x xs)
      s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have text := (k.frame.text e).wrapper
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by cases os <;> exact text
  refine e.located.visitBinding e.link e.incoming.1 e.geometry full ?_ e.geometry.visitorStack
    (e.geometry.frameWord (visitFit _) (by decide))
  exact fun _ _ h i hi => (e.executable _ (offset_in e.geometry.code h hi)).1

theorem AtVisit.admit (k : AtVisit a s) (e : Loaded l a) (image : VisitImage a z)
    (src : Walking a.b (bytes s.mem) q c prior (x::xs) tx) (stage : Staged os.profile a.b (bytes s.mem) q c x) :
    StreamTell.X86_64.Loaded (a.calls (visitSite os.profile)) (visitInput a z s prior x xs (tx x.index)) := by
  have g := e.geometry
  have ret := e.located.visitPC e.link e.incoming.1 g
  have place := image.span.location e.located (prior := prior) (x := x) (xs := xs)
  have geo := src.visitGeometry g image.span ret
  refine ⟨rfl,image.span.linked,place,geo,k.pc,k.live,k.sp,?_,k.arena,k.request,k.freed,k.actions,
    ⟨stage.input src.pending src.valid⟩,k.direction,k.binding e,image.text _ _ _ _ _ k.fixed,image.executable,?_,?_,?_⟩
  · have h := k.link
    rw [k.sp] at h
    exact h
  · exact (e.executable _ ret).2
  · exact fun _ hit => e.readable _ (g.visitReadable (z := z) (calls := a.calls)
      (prior := prior) (x := x) (xs := xs) hit)
  · exact fun _ hit => e.writable _ (g.visitWritable (z := z) (calls := a.calls)
      (prior := prior) (x := x) (xs := xs) hit)

end Quic.ConnTell.X86_64
