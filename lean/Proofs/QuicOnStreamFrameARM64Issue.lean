import Proofs.QuicOnStreamFrameARM64Choose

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

structure Looking (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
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
  pc : s.pc = a.b.peer.entry
  link : reg s 30 = a.b.peer.ret
  arg : reg s 0 = a.b.state
  req : reg s 1 = a.b.request
  dest : reg s 2 = a.b.output

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, []⟩]

theorem issue (e : Loaded load a) (c : Prepared a s) (p : At a s 64) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  have z := c.base
  let u17 := opaa1603e2 s
  have r16 := site16 e p
  have p17 : At a u17 68 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r16
  let t := op97ffff7b u17
  have call := site17 e p17
  have target : t.pc = a.b.peer.entry := by
    unfold t op97ffff7b; dsimp only
    rw [p17.pc]; exact peer_target e
  have resume : u17.pc + 4 = a.b.peer.ret := by
    rw [p17.pc,e.located.resume,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call
  exact ⟨t,path,z.frame,z.view,z.spill,z.live,z.vector,z.thread,z.fpsr,
    z.reserved,z.sp.trans (child_stack a),c.state,c.output,c.inputAddr,c.payload,c.offset,c.stop,
    target,resume,c.arg,c.req,c.output⟩

end Quic.OnStreamFrame.ARM64
