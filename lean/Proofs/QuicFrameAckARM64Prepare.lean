import Proofs.QuicFrameAckARM64Arguments
import Proofs.QuicFrameAckClip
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

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := unsignedBelow x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega

def firstPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+192,4,[(.write,cell os.profile b 128,8)]⟩,
   ⟨b.entry+196,4,[]⟩,
   ⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩,
   ⟨b.entry+212,4,[(.write,cell os.profile b 104,8)]⟩,
   ⟨b.entry+216,4,[]⟩,
   ⟨b.entry+220,4,[]⟩]

theorem firstPrepareScope (e : Loaded l a) : Scoped os.profile a.b (firstPrepareLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 128,8)) (.inr (.inr (.inr (g.frameWord (off := 128) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 104,8)) (.inr (.inr (.inr (g.frameWord (off := 104) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstPrepare (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 192)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 0 = cur) (stop : reg u0 1 = last) :
    ∃ t, Path engine os.profile a.b (firstPrepareLog os a.b) u0 t ∧
      Active a q t 224 ∧
      Working os.profile a.b m (bytes t.mem) ((104,clipped .first wire)::((128,cur)::xs)) ys ∧
      reg t 0 = cur ∧
      reg t 4 = a.b.slot os.profile ∧
      reg t 3 = clipped .first wire ∧
      reg t 5 = 0 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have g := e.geometry
  have p0 := act.pc
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc0 : u0.sp+128 = cell os.profile a.b 128 := congrArg (fun y : Address => y+128) act.sp
  have ok0 : writes os.profile a.b (cell os.profile a.b 128) 8 := (.inr (.inr (.inr (g.frameWord (off := 128) (by cases os <;> decide) (by decide)))))
  let u1 := inst192 u0
  have r0 := at_inst192 (s := u0) e act.frame act.live p0 al
    (Framed.write (s := u0) e act.frame _ _ (by rw [loc0];exact ok0))
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[(.write,u0.sp+128,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) e act.frame (t := u1) (w := cur)
    ok0 (by rw [← loc0,← cursor];rfl)
  have b1 := bank.stackWrite g (i := 128) (by cases os <;> decide) (by
    intro j hj
    have sep := away j hj
    omega) m1
  have p1 : u1.pc = a.b.entry+196 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst196 u1
  have r1 := at_inst196 (s := u1) e f1 act.live p1
  have p2 : u2.pc = a.b.entry+200 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst200 u2
  have r2 := at_inst200 (s := u2) e f1 act.live p2
  have p3 : u3.pc = a.b.entry+204 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst204 u3
  have r3 := at_inst204 (s := u3) e f1 act.live p3
  have p4 : u4.pc = a.b.entry+208 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst208 u4
  have r4 := at_inst208 (s := u4) e f1 act.live p4
  have p5 : u5.pc = a.b.entry+212 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.sp+104 = cell os.profile a.b 104 := congrArg (fun y : Address => y+104) act.sp
  have ok5 : writes os.profile a.b (cell os.profile a.b 104) 8 := (.inr (.inr (.inr (g.frameWord (off := 104) (by cases os <;> decide) (by decide)))))
  have value : reg u5 3 = clipped .first wire := by
    have pick : (if ConditionHolds .LS (AddWithCarry64 (last-cur) (~~~8#64) true).2 then last-cur else 8) = clipped .first wire := by
      rw [seg.clip,cmpLS]
      simp only [decide_eq_true_eq];rfl
    rw [← cursor,← stop] at pick
    exact pick
  let u6 := inst212 u5
  have r5 := at_inst212 (s := u5) e f1 act.live p5 al
    (Framed.write (s := u5) e f1 _ _ (by rw [loc5];exact ok5))
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[(.write,u5.sp+104,8)]⟩] u5 u6 at r5
  rw [loc5] at r5
  obtain ⟨f6,m6⟩ := store_at (s := u5) e f1 (t := u6) (w := clipped .first wire)
    ok5 (by rw [← loc5,← value];rfl)
  have b6 := b1.stackWrite g (i := 104) (by cases os <;> decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj; omega) m6
  have p6 : u6.pc = a.b.entry+216 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst216 u6
  have r6 := at_inst216 (s := u6) e f6 act.live p6
  have p7 : u7.pc = a.b.entry+220 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst220 u7
  have r7 := at_inst220 (s := u7) e f6 act.live p7
  have p8 : u8.pc = a.b.entry+224 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨f6,p8,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,
    b6,cursor,?_,value,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change u0.sp+96 = _
  rw [act.sp];cases os <;> rfl

def extraPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+340,4,[(.write,cell os.profile b 144,8)]⟩,
   ⟨b.entry+344,4,[]⟩,
   ⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[]⟩,
   ⟨b.entry+360,4,[(.write,cell os.profile b 112,8)]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩]

theorem extraPrepareScope (e : Loaded l a) : Scoped os.profile a.b (extraPrepareLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (.inr (.inr (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (.inr (.inr (.inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraPrepare (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 340)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 0 = cur) (stop : reg u0 1 = last) :
    ∃ t, Path engine os.profile a.b (extraPrepareLog os a.b) u0 t ∧
      Active a q t 372 ∧
      Working os.profile a.b m (bytes t.mem) ((112,clipped .extra wire)::((144,cur)::xs)) ys ∧
      reg t 0 = cur ∧
      reg t 4 = a.b.slot os.profile ∧
      reg t 3 = clipped .extra wire ∧
      reg t 5 = 0 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have g := e.geometry
  have p0 := act.pc
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc0 : u0.sp+144 = cell os.profile a.b 144 := congrArg (fun y : Address => y+144) act.sp
  have ok0 : writes os.profile a.b (cell os.profile a.b 144) 8 := (.inr (.inr (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide)))))
  let u1 := inst340 u0
  have r0 := at_inst340 (s := u0) e act.frame act.live p0 al
    (Framed.write (s := u0) e act.frame _ _ (by rw [loc0];exact ok0))
  change Path engine os.profile a.b [⟨a.b.entry+340,4,[(.write,u0.sp+144,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) e act.frame (t := u1) (w := cur)
    ok0 (by rw [← loc0,← cursor];rfl)
  have b1 := bank.stackWrite g (i := 144) (by cases os <;> decide) (by
    intro j hj
    have sep := away j hj
    omega) m1
  have p1 : u1.pc = a.b.entry+344 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst344 u1
  have r1 := at_inst344 (s := u1) e f1 act.live p1
  have p2 : u2.pc = a.b.entry+348 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst348 u2
  have r2 := at_inst348 (s := u2) e f1 act.live p2
  have p3 : u3.pc = a.b.entry+352 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst352 u3
  have r3 := at_inst352 (s := u3) e f1 act.live p3
  have p4 : u4.pc = a.b.entry+356 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst356 u4
  have r4 := at_inst356 (s := u4) e f1 act.live p4
  have p5 : u5.pc = a.b.entry+360 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.sp+112 = cell os.profile a.b 112 := congrArg (fun y : Address => y+112) act.sp
  have ok5 : writes os.profile a.b (cell os.profile a.b 112) 8 := (.inr (.inr (.inr (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))))
  have value : reg u5 3 = clipped .extra wire := by
    have pick : (if ConditionHolds .LS (AddWithCarry64 (last-cur) (~~~16#64) true).2 then last-cur else 16) = clipped .extra wire := by
      rw [seg.clip,cmpLS]
      simp only [decide_eq_true_eq];rfl
    rw [← cursor,← stop] at pick
    exact pick
  let u6 := inst360 u5
  have r5 := at_inst360 (s := u5) e f1 act.live p5 al
    (Framed.write (s := u5) e f1 _ _ (by rw [loc5];exact ok5))
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[(.write,u5.sp+112,8)]⟩] u5 u6 at r5
  rw [loc5] at r5
  obtain ⟨f6,m6⟩ := store_at (s := u5) e f1 (t := u6) (w := clipped .extra wire)
    ok5 (by rw [← loc5,← value];rfl)
  have b6 := b1.stackWrite g (i := 112) (by cases os <;> decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj; omega) m6
  have p6 : u6.pc = a.b.entry+364 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst364 u6
  have r6 := at_inst364 (s := u6) e f6 act.live p6
  have p7 : u7.pc = a.b.entry+368 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst368 u7
  have r7 := at_inst368 (s := u7) e f6 act.live p7
  have p8 : u8.pc = a.b.entry+372 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨f6,p8,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,
    b6,cursor,?_,value,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change u0.sp+96 = _
  rw [act.sp];cases os <;> rfl

end Quic.FrameAck.ARM64
