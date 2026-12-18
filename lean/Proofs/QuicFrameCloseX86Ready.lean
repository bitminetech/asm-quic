import Proofs.QuicFrameCloseX86Call

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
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
  now : s.regs.rbp = (buffers a).now
  request : s.regs.r12 = a.b.request

structure DecoderReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (original a) s
  pc : s.rip = a.b.decoder
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 27
  packet : s.regs.rdi = a.b.packet
  bounds : s.regs.rsi = a.b.request
  output : s.regs.rdx = frameBase a.b
  sp : s.regs.rsp = frameBase a.b - 8

def decoderLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_decoder (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 22)
    (state : s.regs.rdi = a.b.packet) (handle : s.regs.rsi = a.b.request)
    (output : s.regs.rdx = frameBase a.b) :
    ∃ t, Runs a (decoderLog a.b) s t ∧ DecoderReady a t := by
  let t := ope8b5f9ffff s
  have target : s.rip + 5 + (-1611) = a.b.decoder := by rw [pc]; exact decoder_target e
  have run := site9 e (c.atPC pc) (by rw [target]; exact decoder_canonical e)
  obtain ⟨frame,view,spill,link,_⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.now,c.request⟩,
    target,?_,state,handle,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ decoderLog b

theorem to_decoder (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ DecoderReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_decoder e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.FrameClose.X86_64
