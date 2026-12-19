import Proofs.QuicFrameStreamX86Call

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

structure Looking (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = a.b.childSP os.profile
  pc : s.rip = a.b.inner.entry
  link : s.mem.readSize .q s.regs.rsp = a.b.inner.ret
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : s.regs.r12 = a.b.output
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = a.b.inner.request
  payload : s.regs.rdx = (a.b.receiver h).data
  dest : s.regs.rcx = a.b.output
  next : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 h.next

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 226, 5, [(.write, frameBase p - 8, 8)]⟩]

theorem issue (e : Loaded load a) {h : Header} (c : Marshalled a h s) (p : At a s 226) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a h t := by
  have z := c.base
  let t := ope839d3ffff s
  have call := site64 e p (by rw [p.pc,receiver_target e]; exact receiver_canonical e)
  have target : t.rip = a.b.inner.entry := by
    unfold t ope839d3ffff; dsimp only
    rw [p.pc]; exact receiver_target e
  have resume : s.rip + 5 = a.b.inner.ret := by
    rw [p.pc,e.geometry.receiverReturn,BitVec.add_assoc]
    cases os <;> rfl
  have ctl : Control a (original a) s := ⟨z.sp,z.frame,z.view,z.spill⟩
  obtain ⟨frame,view,spill,link,mem⟩ := nested_return e ctl (t := t) a.b.inner.ret
    (by rw [← resume]; rfl)
  have below := (nested_cell e).2
  refine ⟨t,?_,frame,view,spill,z.live,z.ambient,z.r14,z.r15,
    (congrArg (· - 8) z.sp).trans (child_stack a),target,?_,?_,c.answer,
    c.output,c.arg,c.req,c.payload,c.dest,?_⟩
  · simp only [observe,p.pc,z.sp] at call
    exact call
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [z.sp]; exact link
  · intro j hj
    rw [mem,wordPreserved]
    · exact c.words j hj
    change j < 6 at hj
    rw [e.geometry.args_pos _ (by omega),e.geometry.args_absolute]
    rw [frame_eq _ os] at below ⊢
    unfold buffers at *
    omega
  · rw [mem,wordPreserved]
    · exact c.next
    unfold buffers at below ⊢
    omega

end Quic.FrameStream.X86_64
