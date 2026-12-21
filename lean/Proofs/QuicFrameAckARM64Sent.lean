import Proofs.QuicFrameAckARM64ThroughSpace
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64DelaySites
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

def sentLog (k : SpaceID) (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[(.read,cell os.profile b 168,8)]⟩,
   ⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,4,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨b.entry+132,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+136,4,[]⟩,
   ⟨b.entry+140,4,[]⟩]

theorem sentScope (k : SpaceID) (e : Loaded l a) : Scoped os.profile a.b (sentLog k os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 168,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 168) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+k.offset+8,8)) (.inl (k.nextHit g)))) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem sent (e : Loaded l a) {u0 : Arm64.State} {m : Bytes} {q : Input} {k : SpaceID}
    {largest nextPN cursor stop : Address} {ys : Slots}
    (act : Active a q u0 120)
    (bank : Working os.profile a.b m (bytes u0.mem) ((168,k.offset)::held a) ys)
    (word : (64,largest) ∈ ys)
    (pn : wordAt (bytes u0.mem) (a.b.connection+k.offset+8) = nextPN)
    (cur : reg u0 20 = cursor)
    (last : reg u0 21 = stop) :
    ∃ t, Path engine os.profile a.b (sentLog k os a.b) u0 t ∧
      Active a q t (if nextPN.toNat ≤ largest.toNat then 600 else 144) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 20 = cursor ∧ reg t 21 = stop := by
  have g := e.geometry
  have offset : wordAt (bytes u0.mem) (cell os.profile a.b 168) = k.offset :=
    bank.bank.value _ _ List.mem_cons_self
  have val : wordAt (bytes u0.mem) (workAt a.b 64) = largest := bank.work.value _ _ word
  have p0 := act.pc
  have live := act.live
  have sp := act.sp
  have f0 := act.frame
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp];exact g.fp_aligned
  have loc0 : u0.sp+168 = cell os.profile a.b 168 := congrArg (fun y : Address => y+168) sp
  have value0 : u0.mem.read64 (u0.sp+168) = k.offset := by
    rw [loc0,read_word _ _ (g.frameFit (d := 168) (by cases os <;> decide))]
    exact offset
  have r0 := at_inst120 (s := u0) e f0 live p0 al
    (Framed.read (s := u0) e f0 _ _ (by rw [loc0];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 168) (by cases os <;> decide) (by decide))))))))
  let u1 := inst120 u0
  change Path engine os.profile a.b [⟨a.b.entry+120,4,[(.read,u0.sp+168,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have p1 : u1.pc = a.b.entry+124 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst124 (s := u1) e f0 live p1
  let u2 := inst124 u1
  change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+128 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : reg u2 0+8 = a.b.connection+k.offset+8 := by
    change reg u0 19+u0.mem.read64 (u0.sp+168)+8 = _
    rw [value0,show reg u0 19 = a.b.connection from act.connection]
  have value2 : u2.mem.read64 (reg u2 0+8) = nextPN := by
    rw [loc2,read_word _ _ (k.nextFit g)]
    exact pn
  have r2 := at_inst128 (s := u2) e f0 live p2
    (Framed.read (s := u2) e f0 _ _ (by rw [loc2];exact .inl (k.nextHit g)))
  let u3 := inst128 u2
  change Path engine os.profile a.b [⟨a.b.entry+128,4,[(.read,reg u2 0+8,8)]⟩] u2 u3 at r2
  rw [loc2] at r2
  have p3 : u3.pc = a.b.entry+132 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : reg u3 28+64 = workAt a.b 64 := congrArg (fun y : Address => y+64) act.work
  have value3 : u3.mem.read64 (reg u3 28+64) = largest := by
    rw [loc3,read_word _ _ (g.workFit (d := 64) (by decide))]
    exact val
  have r3 := at_inst132 (s := u3) e f0 live p3
    (Framed.read (s := u3) e f0 _ _ (by rw [loc3];exact (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide))))))))
  let u4 := inst132 u3
  change Path engine os.profile a.b [⟨a.b.entry+132,4,[(.read,reg u3 28+64,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  have p4 : u4.pc = a.b.entry+136 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst136 (s := u4) e f0 live p4
  let u5 := inst136 u4
  change Path engine os.profile a.b [⟨a.b.entry+136,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+140 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst140 (s := u5) e f0 live p5
  have cmp : ConditionHolds .CS u5.pstate = decide (nextPN.toNat ≤ largest.toNat) := by
    rw [← value2,← value3]
    exact unsignedCarry _ _
  simp only [inst140,cmp,decide_eq_true_eq] at r5
  by_cases h : nextPN.toNat ≤ largest.toNat
  · rw [if_pos h] at r5 ⊢
    have tgt : u5.pc+460 = a.b.entry+600 := by
      rw [p5,BitVec.add_assoc];rfl
    rw [tgt] at r5
    let t := {u5 with pc := a.b.entry+600}
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] u5 t at r5
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
      ⟨f0,rfl,sp,act.arena,act.work,act.space,act.connection,act.ranges,live,act.vectors,act.platform⟩,
      rfl,cur,last⟩
  · rw [if_neg h] at r5 ⊢
    have tgt : u5.pc+4 = a.b.entry+144 := by
      rw [p5,BitVec.add_assoc];rfl
    rw [tgt] at r5
    let t := {u5 with pc := a.b.entry+144}
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] u5 t at r5
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
      ⟨f0,rfl,sp,act.arena,act.work,act.space,act.connection,act.ranges,live,act.vectors,act.platform⟩,
      rfl,cur,last⟩

end Quic.FrameAck.ARM64
