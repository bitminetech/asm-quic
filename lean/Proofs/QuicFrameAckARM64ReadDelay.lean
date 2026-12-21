import Proofs.QuicFrameAckARM64ThroughSent
import Proofs.QuicFrameAckARM64Arithmetic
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

def readDelayLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+144,4,[(.read,workAt b 80,8)]⟩,
   ⟨b.entry+148,4,[(.read,workAt b 72,8)]⟩,
   ⟨b.entry+152,4,[(.read,b.connection+2088,8)]⟩]

theorem readDelayScope (e : Loaded l a) : Scoped os.profile a.b (readDelayLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 80,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 80) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 72,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 72) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2088,8)) (.inl (g.connHit (d := 2088) (by decide) (by decide))))) ?_
  exact .empty

theorem readDelay (e : Loaded l a) {u0 : Arm64.State} {m : Bytes} {x : Packet}
    {next count raw cursor stop : Address} {ys : Slots} (valid : x.Valid a.b m)
    (act : Active a x.q u0 144)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ((88,next)::(80,count)::(72,raw)::ys))
    (cur : reg u0 20 = cursor)
    (last : reg u0 21 = stop) :
    ∃ t, Path engine os.profile a.b (readDelayLog os a.b) u0 t ∧
      Active a x.q t 156 ∧
      Working os.profile a.b m (bytes t.mem) (held a)
        ((80,count)::(72,raw)::ys) ∧
      reg t 20 = cursor ∧ reg t 21 = stop ∧ reg t 24 = count ∧
      reg t 9 = raw ∧ reg t 10 = x.exponent := by
  have g := e.geometry
  have rest := bank.restrictWork (zs := (80,count)::(72,raw)::ys)
    (fun _ h => List.mem_cons_of_mem _ h)
  have p0 := act.pc
  have f0 := act.frame
  have b0 := rest
  have loc0 : reg u0 28+80 = workAt a.b 80 := congrArg (fun y : Address => y+80) act.work
  have value0 : u0.mem.read64 (reg u0 28+80) = count := by
    rw [loc0,read_word _ _ (g.workFit (d := 80) (by decide))]
    exact b0.work.value _ _ (by simp)
  have r0 := at_inst144 (s := u0) e f0 act.live p0
    (Framed.read (s := u0) e f0 _ _ (by rw [loc0];exact (.inr (.inr (.inr (.inl (g.workHit (d := 80) (by decide) (by decide))))))))
  let u1 := inst144 u0
  change Path engine os.profile a.b [⟨a.b.entry+144,4,[(.read,reg u0 28+80,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have p1 : u1.pc = a.b.entry+148 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : reg u1 28+72 = workAt a.b 72 := congrArg (fun y : Address => y+72) act.work
  have value1 : u1.mem.read64 (reg u1 28+72) = raw := by
    rw [loc1,read_word _ _ (g.workFit (d := 72) (by decide))]
    exact b0.work.value _ _ (by simp)
  have r1 := at_inst148 (s := u1) e f0 act.live p1
    (Framed.read (s := u1) e f0 _ _ (by rw [loc1];exact (.inr (.inr (.inr (.inl (g.workHit (d := 72) (by decide) (by decide))))))))
  let u2 := inst148 u1
  change Path engine os.profile a.b [⟨a.b.entry+148,4,[(.read,reg u1 28+72,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  have p2 : u2.pc = a.b.entry+152 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : reg u2 19+2088 = a.b.connection+2088 := congrArg (fun y : Address => y+2088) act.connection
  have value2 : u2.mem.read64 (reg u2 19+2088) = x.exponent := by
    rw [loc2,read_word _ _ (g.exponentFit)]
    exact valid.delayShift g b0
  have r2 := at_inst152 (s := u2) e f0 act.live p2
    (Framed.read (s := u2) e f0 _ _ (by rw [loc2];exact (.inl (g.connHit (d := 2088) (by decide) (by decide)))))
  let u3 := inst152 u2
  change Path engine os.profile a.b [⟨a.b.entry+152,4,[(.read,reg u2 19+2088,8)]⟩] u2 u3 at r2
  rw [loc2] at r2
  have p3 : u3.pc = a.b.entry+156 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r0.append (r1.append (r2)),
    ⟨f0,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,
    b0,cur,last,value0,value1,value2⟩

end Quic.FrameAck.ARM64
