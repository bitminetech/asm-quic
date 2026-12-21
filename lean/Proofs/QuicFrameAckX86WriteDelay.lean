import Proofs.QuicFrameAckX86ReadDelay
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86DelaySites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def writeDelayLog (b : Buffers) : List Event :=
  [⟨b.entry+212,4,[(.write,workAt b 88,8)]⟩]

theorem writeDelayScope (e : Loaded l a) : Scoped os.profile a.b (writeDelayLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 88,8)) (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))) ?_
  exact .empty

theorem writeDelay (e : Loaded l a) {u0 : Cpu} {m : Bytes} {q : Input}
    {cursor stop count value largest : Address}
    (act : Active a q u0 212)
    (bank : Working os.profile a.b m (bytes u0.mem) ((8,count)::held a)
      [(64,largest),(104,0),(96,q.kind)])
    (cur : u0.regs.rbp = cursor)
    (last : u0.regs.r12 = stop)
    (scaledValue : u0.regs.rax = value) :
    ∃ t, Path engine os.profile a.b (writeDelayLog a.b) u0 t ∧
      Active a q t 216 ∧
      Working os.profile a.b m (bytes t.mem) ((8,count)::held a)
        [(88,value),(64,largest),(104,0),(96,q.kind)] ∧
      t.regs.rbp = cursor ∧ t.regs.r12 = stop := by
  have g := e.geometry
  have ok : writes os.profile a.b (workAt a.b 88) 8 := (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))
  have loc : u0.regs.r14+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act.work
  let t := inst212 u0
  have path := at_inst212 (s := u0) e act.frame act.live act.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨u0.rip,4,[(.write,u0.regs.r14+88,8)]⟩] u0 t at path
  rw [act.pc,loc] at path
  have pc : t.rip = a.b.entry+216 := by
    change u0.rip+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at (s := u0) e act.frame (t := t) (w := value)
    ok (by rw [← loc,← scaledValue];rfl)
  have result := bank.workWrite g (i := 88) (by decide) (by simp) mem
  exact ⟨t,path,⟨frame,pc,act.sp,act.arena,act.work,act.space,act.connection,
    act.live,act.direction,act.ambient⟩,result,cur,last⟩

end Quic.FrameAck.X86_64
