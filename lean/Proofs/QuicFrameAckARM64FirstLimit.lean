import Proofs.QuicFrameAckARM64ThroughFirst
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstLimitLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+292,4,[]⟩,
   ⟨b.entry+296,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[]⟩]

theorem firstLimitScope (e : Loaded l a) : Scoped os.profile a.b (firstLimitLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem above (x y : Address) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have ls := cmpLS x y
  change (!ConditionHolds .HI _) = _ at ls
  cases h : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 <;>
    simp [h] at ls ⊢ <;> omega

theorem firstLimit (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    {cur last largest first count : Address}
    (act : Active a q u0 292)
    (top : wordAt (bytes u0.mem) (workAt a.b 64) = largest)
    (cursor : reg u0 0 = cur) (val : reg u0 1 = first)
    (stop : reg u0 21 = last) (num : reg u0 24 = count) :
    ∃ t, Path engine os.profile a.b (firstLimitLog os a.b) u0 t ∧
      Active a q t (if largest.toNat < first.toNat then 592 else 308) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 20 = cur ∧ reg t 21 = last ∧
      reg t 24 = count ∧
      reg t 9 = largest ∧ reg t 1 = first := by
  have g := e.geometry
  have loc : reg u0 28+64 = workAt a.b 64 := congrArg (fun x : Address => x+64) act.work
  have load : u0.mem.read64 (reg u0 28+64) = largest := by
    rw [loc,read_word _ _ (g.workFit (d := 64) (by decide)),top]
  have p0 := act.pc
  have r0 := at_inst292 (s := u0) e act.frame act.live p0
  let u1 := inst292 u0
  have p1 : u1.pc = a.b.entry+296 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst296 (s := u1) e act.frame act.live p1
    (Framed.read (s := u1) e act.frame _ _ (by change reads os.profile a.b (reg u0 28+64) 8;rw [loc];exact (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide))))))))
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[(.read,reg u0 28+64,8)]⟩] u1 (inst296 u1) at r1
  rw [loc] at r1
  let u2 := inst296 u1
  have p2 : u2.pc = a.b.entry+300 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst300 (s := u2) e act.frame act.live p2
  let u3 := inst300 u2
  have p3 : u3.pc = a.b.entry+304 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst304 (s := u3) e act.frame act.live p3
  have test : ConditionHolds .HI u3.pstate = decide (largest.toNat < first.toNat) := by
    rw [← load,← val]
    exact above _ _
  simp only [inst304,test,decide_eq_true_eq] at r3
  by_cases take : largest.toNat < first.toNat
  · rw [if_pos take] at r3 ⊢
    have tgt : u3.pc+288 = a.b.entry+592 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      cursor,stop,num,load,val⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.pc+4 = a.b.entry+308 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,
      cursor,stop,num,load,val⟩

end Quic.FrameAck.ARM64
