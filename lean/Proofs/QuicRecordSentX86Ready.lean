import Proofs.QuicRecordSentX86Call

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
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
  reserved : s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  state : s.regs.rbx = (buffers a).state
  request : s.regs.rbp = (buffers a).request
  conn : s.regs.r12 = a.b.conn a.x

structure RecordReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  pc : s.rip = a.b.record
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 44
  connection : s.regs.rdi = a.b.conn a.x
  index : s.regs.rsi = a.b.conn a.x + 2216
  output : s.regs.rdx = frameBase a.b + 8
  sp : s.regs.rsp = frameBase a.b - 8

def recordLog (p : Buffers) : List Event :=
  [⟨p.entry + 39, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_record (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 39)
    (state : s.regs.rdi = a.b.conn a.x) (handle : s.regs.rsi = a.b.conn a.x + 2216)
    (output : s.regs.rdx = frameBase a.b + 8) :
    ∃ t, Runs a (recordLog a.b) s t ∧ RecordReady a t := by
  let t := ope8a4ffffff s
  have target : s.rip + 5 + (-92) = a.b.record := by rw [pc]; exact record_target e
  have run := site12 e (c.atPC pc) (by rw [target]; exact record_canonical e)
  obtain ⟨frame,view,spill,link,_⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.request,c.conn⟩,
    target,?_,state,handle,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ recordLog b

theorem to_record (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ RecordReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_record e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.RecordSent.X86_64
