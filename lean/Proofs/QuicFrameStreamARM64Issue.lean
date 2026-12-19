import Proofs.QuicFrameStreamARM64Call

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

structure Looking (a : Invocation os) (h : Header) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = a.b.childSP os.profile
  pc : s.pc = a.b.inner.entry
  link : reg s 30 = a.b.inner.ret
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : reg s 21 = a.b.output
  arg : reg s 0 = a.b.state
  req : reg s 1 = a.b.inner.request
  payload : reg s 2 = (a.b.receiver h).data
  dest : reg s 3 = a.b.output
  next : reg s 23 = BitVec.ofNat 64 h.next

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 224, 4, []⟩]

theorem issue (e : Loaded load a) {h : Header} (c : Marshalled a h s) (p : At a s 224) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a h t := by
  have z := c.base
  let t := op97fff54c s
  have call := site56 e p
  have target : t.pc = a.b.inner.entry := by
    unfold t op97fff54c; dsimp only
    rw [p.pc]; exact receiver_target e
  have resume : s.pc + 4 = a.b.inner.ret := by
    rw [p.pc,e.geometry.receiverReturn,BitVec.add_assoc]
    cases os <;> rfl
  exact ⟨t,call,z.frame,z.view,z.spill,z.live,z.vector,z.thread,z.fpsr,z.reserved,
    z.x25,z.x26,z.x27,z.x28,z.sp.trans (child_stack a),target,resume,c.words,c.answer,
    c.output,c.arg,c.req,c.payload,c.dest,c.next⟩

end Quic.FrameStream.ARM64
