import Proofs.QuicFrameAckARM64ThroughLimit
import Proofs.QuicFrameAckRows
import Proofs.QuicFrameAckARM64PairSites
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

def seedLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩,
   ⟨b.entry+312,4,[(.write,workAt b 128,16)]⟩,
   ⟨b.entry+316,4,[]⟩]

theorem seedScope (e : Loaded l a) : Scoped os.profile a.b (seedLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 128,16)) (.inr (.inl (g.workHit (d := 128) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem seed (e : Loaded l a) {q : Input} {u0 : Arm64.State} {m : Bytes} {ys : Slots}
    {cur last largest first count : Address}
    (act : Active a q u0 308)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ys)
    (away : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last)
    (num : reg u0 24 = count)
    (top : reg u0 9 = largest) (val : reg u0 1 = first) :
    ∃ t, Path engine os.profile a.b (seedLog os a.b) u0 t ∧
      Active a q t 320 ∧
      Working os.profile a.b m (bytes t.mem) (held a)
        ((136,largest)::(128,largest-first)::ys) ∧
      reg t 20 = cur ∧ reg t 21 = last ∧
      reg t 24 = count ∧ reg t 25 = largest-first ∧ reg t 26 = 1 := by
  have g := e.geometry
  have p0 := act.pc
  have fresh : ∀ j ∈ ys.map Prod.fst, 128+8 ≤ j ∨ j+8 ≤ 128 := fun j hj => .inr (away j hj)
  have fresh' : ∀ j ∈ ((128,largest-first)::ys).map Prod.fst, 136+8 ≤ j ∨ j+8 ≤ 136 := by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · decide
    · have := away j hj;omega
  have low : writes os.profile a.b (workAt a.b 128) 8 := (.inr (.inl (g.workHit (d := 128) (by decide) (by decide))))
  have high : writes os.profile a.b (workAt a.b 136) 8 := (.inr (.inl (g.workHit (d := 136) (by decide) (by decide))))
  let u1 := inst308 u0
  have r0 := at_inst308 e act.frame act.live p0
  have p1 : u1.pc = a.b.entry+312 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc : reg u1 23 = workAt a.b 128 := act.ranges
  have next : reg u1 23 + 0 + 8 = workAt a.b 136 := by
    rw [loc,show workAt a.b 128 + 0 = workAt a.b 128 by simp,nextWord]
  have sub : reg u1 25 = largest-first := by rw [← top,← val];rfl
  let u2 := inst312 u1
  have r1 := at_inst312 (s := u1) e act.frame act.live p1
    (Framed.write (s := u1) e act.frame _ _ (by rw [loc];exact low))
    (Framed.write (s := u1) e act.frame _ _ (by rw [next];exact high))
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[(.write,reg u1 23,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (reg u1 23) (reg u1 25)}
  obtain ⟨fr,lo⟩ := store_at (s := u1) (t := mid) (w := largest-first)
    e act.frame low (by rw [← loc,← sub])
  obtain ⟨f,hi⟩ := store_at (s := mid) (t := u2) (w := largest)
    e fr high (by rw [← next,← top];rfl)
  have savedLow := bank.workWrite g (i := 128) (by decide) fresh lo
  have savedBoth := savedLow.workWrite g (i := 136) (by decide) fresh' hi
  have p2 : u2.pc = a.b.entry+316 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst316 e f act.live p2
  have p3 : (inst316 u2).pc = a.b.entry+320 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append (r2)),⟨f,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,
    savedBoth,cursor,stop,num,sub,rfl⟩

end Quic.FrameAck.ARM64
