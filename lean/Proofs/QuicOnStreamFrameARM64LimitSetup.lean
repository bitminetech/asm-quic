import Proofs.QuicOnStreamFrameLocal
import Proofs.QuicOnStreamFrameARM64Guard
import Proofs.QuicOnStreamFrameLimitWords


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 124 + (-284) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-160) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes s.mem) (original a) :=
  fun v h => f.outside v (e.geometry.eventProtected h)

structure Limiting (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = a.b.childSP os.profile
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input
  pc : s.pc = a.b.limitsEntry
  link : reg s 30 = a.b.limitsResume os.profile
  slot : reg s 0 = pointer a.input
  owner : reg s 1 = connection a.input
  receive : reg s 2 = a.b.limitArgs os.profile
  dest : reg s 3 = a.b.output
  stream : reg s 25 = selected a.input
  ptr : reg s 26 = pointer a.input
  offsetWord : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8)
  staged : Staged a.input os.profile (bytes s.mem)

end Quic.OnStreamFrame.ARM64
