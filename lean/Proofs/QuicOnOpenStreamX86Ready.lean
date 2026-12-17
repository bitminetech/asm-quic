import Proofs.QuicOnOpenStreamX86Call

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

structure Held (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  reserved : s.regs.r12 = a.initial.regs.r12 ∧
    s.regs.r13 = a.initial.regs.r13 ∧
    s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  state : s.regs.rbx = (buffers a).state
  actions : s.regs.rbp = (buffers a).actions
  event : wordAt (bytes s.mem) (frameBase (buffers a)) = (buffers a).event

structure LookupReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  pc : s.rip = a.b.lookup
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 33
  state : s.regs.rdi = a.b.state
  handle : s.regs.rsi = a.b.event + 16
  output : s.regs.rdx = frameBase a.b + 8
  sp : s.regs.rsp = frameBase a.b - 8

def connLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_lookup (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 28)
    (state : s.regs.rdi = a.b.state) (handle : s.regs.rsi = a.b.event + 16)
    (output : s.regs.rdx = frameBase a.b + 8) :
    ∃ t, Runs a (connLog a.b) s t ∧ LookupReady a t := by
  let t := ope84f4affff s
  have target : s.rip + 5 + (-46513) = a.b.lookup := by rw [pc]; exact conn_target e
  have run := site9 e (c.atPC pc) (by rw [target]; exact conn_canonical e)
  obtain ⟨frame,view,spill,event,link,_⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.actions,event⟩,
    target,?_,state,handle,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ connLog b

theorem to_lookup (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ LookupReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_lookup e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.OnOpenStream.X86_64
