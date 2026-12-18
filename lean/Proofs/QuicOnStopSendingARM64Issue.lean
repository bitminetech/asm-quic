import Proofs.QuicOnStopSendingARM64Call

namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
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
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = a.b.childSP os.profile
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  errorCode : reg s 21 = BitVec.ofNat 64 a.input.errorCode.val
  pc : s.pc = a.b.peer.entry
  link : reg s 30 = a.b.peer.ret
  arg : reg s 0 = a.b.state
  req : reg s 1 = a.b.request
  dest : reg s 2 = a.b.output

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 32, 4, []⟩]

theorem issue (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have fit := subvalid e.geometry.event e.geometry.maximum.1
  have arg : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have req : reg s 1 = a.b.request := (c.kept 1 (by decide)).trans e.request
  have dest : reg s 2 = a.b.output := (c.kept 2 (by decide)).trans e.output
  have can : s.mem.canRead (reg s 1+16) 8 = true := by
    rw [req]; exact Framed.read e c.atPC.frame _ _ (.inl e.geometry.maximum.1)
  have val : s.mem.read64 (reg s 1+16) = BitVec.ofNat 64 a.input.errorCode.val := by
    rw [req,read_word _ _ fit,view.maximum e.geometry a.input]
  have p5 := c.atPC
  let s6 := opaa0003f3 s
  have r5 := site5 e p5
  have p6 : At a s6 24 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let s7 := opaa0203f4 s6
  have r6 := site6 e p6
  have p7 : At a s7 28 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let s8 := opf9400835 s7
  have r7 := site7 e p7 can
  have p8 : At a s8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let t := op97fffeb0 s8
  have r8 := site8 e p8
  have target : t.pc = a.b.peer.entry := by
    unfold t op97fffeb0; dsimp only
    rw [p8.pc]; exact peer_target e
  have resume : s8.pc + 4 = a.b.peer.ret := by
    rw [p8.pc,e.located.resume,BitVec.add_assoc]
    cases os <;> rfl
  have run := (((r5.append r6).append r7).append r8)
  refine ⟨t,?_,c.atPC.frame,view,spill,c.atPC.live,c.vector,c.thread,c.fpsr,
    ?_,c.kept 25 (by decide),c.kept 26 (by decide),c.kept 27 (by decide),c.kept 28 (by decide),
    c.sp.trans (child_stack a),arg,dest,val,target,resume,arg,req,dest⟩
  · have req' : reg s7 1 = (buffers a).request := req
    simp only [observe,List.cons_append,List.nil_append,req'] at run
    exact run
  · exact ⟨c.kept 18 (by decide),rfl⟩

end Quic.OnStopSending.ARM64
