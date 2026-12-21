import Proofs.QuicFrameAckARM64ReadDelay
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64DelaySites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def writeDelayLog (b : Buffers) : List Event :=
  [⟨b.entry+172,4,[(.write,workAt b 88,8)]⟩]

theorem writeDelayScope (e : Loaded l a) : Scoped os.profile a.b (writeDelayLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 88,8)) (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))) ?_
  exact .empty

theorem writeDelay (e : Loaded l a) {u0 : Arm64.State} {m : Bytes} {q : Input}
    {cursor stop count value largest : Address}
    (act : Active a q u0 172)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a)
      [(64,largest),(104,0),(96,q.kind)])
    (cur : reg u0 20 = cursor)
    (last : reg u0 21 = stop)
    (num : reg u0 24 = count)
    (scaledValue : reg u0 9 = value) :
    ∃ t, Path engine os.profile a.b (writeDelayLog a.b) u0 t ∧
      Active a q t 176 ∧
      Working os.profile a.b m (bytes t.mem) (held a)
        [(88,value),(64,largest),(104,0),(96,q.kind)] ∧
      reg t 20 = cursor ∧ reg t 21 = stop ∧ reg t 24 = count := by
  have g := e.geometry
  have ok : writes os.profile a.b (workAt a.b 88) 8 := (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))
  have loc : reg u0 28+88 = workAt a.b 88 := congrArg (fun y : Address => y+88) act.work
  let t := inst172 u0
  have path := at_inst172 (s := u0) e act.frame act.live act.pc
    (Framed.write (s := u0) e act.frame _ _ (by rw [loc];exact ok))
  change Path engine os.profile a.b [⟨a.b.entry+172,4,[(.write,reg u0 28+88,8)]⟩] u0 t at path
  rw [loc] at path
  have pc : t.pc = a.b.entry+176 := by
    change u0.pc+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at (s := u0) e act.frame (t := t) (w := value)
    ok (by rw [← loc,← scaledValue];rfl)
  have result := bank.workWrite g (i := 88) (by decide) (by simp) mem
  exact ⟨t,path,⟨frame,pc,act.sp,act.arena,act.work,act.space,act.connection,
    act.ranges,act.live,act.vectors,act.platform⟩,result,cur,last,num⟩

end Quic.FrameAck.ARM64
