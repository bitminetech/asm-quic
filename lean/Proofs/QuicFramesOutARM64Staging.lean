import Proofs.QuicFramesOutARM64PutSites
import Proofs.QuicFramesOutPutStage

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Nat} {xs : List (Nat × Address)}

def stageErrorLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+348,4,[(.write,cell pr b 32,8)]⟩,
   ⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[(.write,cell pr b 40,8)]⟩,
   ⟨b.entry+360,4,[(.write,cell pr b 64,8)]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩,
   ⟨b.entry+372,4,[]⟩]

theorem stageErrorScope (e : Loaded l a) : Scoped os.profile a.b (stageErrorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageError (e : Loaded l a) (h : Active a s 348 n)
    (bank : Installed os.profile a.b m (bytes s.mem) xs) (room : putRoom os.profile xs)
    {dst : Address} (dest : reg s 0 = dst)
    (num : reg s 1 = (VarField.error.number a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (stageErrorLog os.profile a.b) s t ∧
      BeforePut a m n (putSaved os.profile dst xs) .error t := by
  have g := e.geometry
  have p0 : s.pc = a.b.entry + 348 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst348 s
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have loc0 : s.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];rfl
  have r0 := at_inst348 (s := s) e h.frame h.live p0 al (h.frame.write e _ _ (by rw [loc0];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+348,4,[(.write,s.sp+32,8)]⟩] s u1 at r0
  rw [loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (VarField.error.number a.b).toBitVec) wr0
    (by rw [← loc0,← num];rfl)
  have p1 : u1.pc = a.b.entry + 352 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst352 u1
  have r1 := at_inst352 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+352,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 356 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst356 u2
  have wr8 := g.cellWrite (i := 40) (by cases os <;> decide)
  have loc8 : u2.sp+40 = cell os.profile a.b 40 := by
    change s.sp+40 = _
    rw [h.sp];rfl
  have r2 := at_inst356 (s := u2) e fr0 h.live p2 al (fr0.write e _ _ (by rw [loc8];exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+356,4,[(.write,u2.sp+40,8)]⟩] u2 u3 at r2
  rw [loc8] at r2
  obtain ⟨fr8,mem8⟩ := store_at e fr0 (t := u3) (w := 8) wr8
    (by rw [← loc8];rfl)
  have p3 : u3.pc = a.b.entry + 360 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst360 u3
  have wr32 := g.cellWrite (i := 64) (by cases os <;> decide)
  have loc32 : u3.sp+64 = cell os.profile a.b 64 := by
    change s.sp+64 = _
    rw [h.sp];rfl
  have r3 := at_inst360 (s := u3) e fr8 h.live p3 al (fr8.write e _ _ (by rw [loc32];exact wr32))
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[(.write,u3.sp+64,8)]⟩] u3 u4 at r3
  rw [loc32] at r3
  obtain ⟨fr32,mem32⟩ := store_at e fr8 (t := u4) (w := dst) wr32
    (by rw [← loc32,← dest];rfl)
  have p4 : u4.pc = a.b.entry + 364 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst364 u4
  have r4 := at_inst364 (s := u4) e fr32 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+364,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 368 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst368 u5
  have r5 := at_inst368 (s := u5) e fr32 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry + 372 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst372 u6
  have r6 := at_inst372 (s := u6) e fr32 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+372,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry + 376 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc];rfl
  have bd : bodyStart os.profile = 32 := by cases os <;> rfl
  have bank' := bank.prepareValue (j := .error) (dst := dst) (u := bytes u1.mem) (v := bytes u3.mem)
    (w := bytes u4.mem) g room (by rw [VarField.input,localPtr,bd];exact mem0)
    (by rw [VarField.cap,localPtr,bd];exact mem8) (by rw [bd];exact mem32)
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨fr32,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank',
    List.mem_cons_of_mem _ (.head _),room.fresh dst,?_,?_,?_⟩
  · change s.sp+32 = _
    rw [h.sp,VarField.input,localPtr,bd];rfl
  · change s.sp+40 = _
    rw [h.sp,VarField.cap,localPtr,bd];rfl
  · change s.sp+48 = _
    rw [h.sp,VarField.out,localPtr,bd];rfl

def stageOffsetLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+672,4,[(.write,cell pr b 32,8)]⟩,
   ⟨b.entry+676,4,[]⟩,
   ⟨b.entry+680,4,[(.write,cell pr b 40,8)]⟩,
   ⟨b.entry+684,4,[(.write,cell pr b 64,8)]⟩,
   ⟨b.entry+688,4,[]⟩,
   ⟨b.entry+692,4,[]⟩,
   ⟨b.entry+696,4,[]⟩]

theorem stageOffsetScope (e : Loaded l a) : Scoped os.profile a.b (stageOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 692)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 696)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageOffset (e : Loaded l a) (h : Active a s 672 n)
    (bank : Installed os.profile a.b m (bytes s.mem) xs) (room : putRoom os.profile xs)
    {dst : Address} (dest : reg s 0 = dst)
    (num : reg s 1 = (VarField.offset.number a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (stageOffsetLog os.profile a.b) s t ∧
      BeforePut a m n (putSaved os.profile dst xs) .offset t := by
  have g := e.geometry
  have p0 : s.pc = a.b.entry + 672 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst672 s
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have loc0 : s.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];rfl
  have r0 := at_inst672 (s := s) e h.frame h.live p0 al (h.frame.write e _ _ (by rw [loc0];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+672,4,[(.write,s.sp+32,8)]⟩] s u1 at r0
  rw [loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (VarField.offset.number a.b).toBitVec) wr0
    (by rw [← loc0,← num];rfl)
  have p1 : u1.pc = a.b.entry + 676 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst676 u1
  have r1 := at_inst676 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+676,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 680 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst680 u2
  have wr8 := g.cellWrite (i := 40) (by cases os <;> decide)
  have loc8 : u2.sp+40 = cell os.profile a.b 40 := by
    change s.sp+40 = _
    rw [h.sp];rfl
  have r2 := at_inst680 (s := u2) e fr0 h.live p2 al (fr0.write e _ _ (by rw [loc8];exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+680,4,[(.write,u2.sp+40,8)]⟩] u2 u3 at r2
  rw [loc8] at r2
  obtain ⟨fr8,mem8⟩ := store_at e fr0 (t := u3) (w := 8) wr8
    (by rw [← loc8];rfl)
  have p3 : u3.pc = a.b.entry + 684 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst684 u3
  have wr32 := g.cellWrite (i := 64) (by cases os <;> decide)
  have loc32 : u3.sp+64 = cell os.profile a.b 64 := by
    change s.sp+64 = _
    rw [h.sp];rfl
  have r3 := at_inst684 (s := u3) e fr8 h.live p3 al (fr8.write e _ _ (by rw [loc32];exact wr32))
  change Path engine os.profile a.b [⟨a.b.entry+684,4,[(.write,u3.sp+64,8)]⟩] u3 u4 at r3
  rw [loc32] at r3
  obtain ⟨fr32,mem32⟩ := store_at e fr8 (t := u4) (w := dst) wr32
    (by rw [← loc32,← dest];rfl)
  have p4 : u4.pc = a.b.entry + 688 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst688 u4
  have r4 := at_inst688 (s := u4) e fr32 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+688,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 692 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst692 u5
  have r5 := at_inst692 (s := u5) e fr32 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+692,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry + 696 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst696 u6
  have r6 := at_inst696 (s := u6) e fr32 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+696,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry + 700 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc];rfl
  have bd : bodyStart os.profile = 32 := by cases os <;> rfl
  have bank' := bank.prepareValue (j := .offset) (dst := dst) (u := bytes u1.mem) (v := bytes u3.mem)
    (w := bytes u4.mem) g room (by rw [VarField.input,localPtr,bd];exact mem0)
    (by rw [VarField.cap,localPtr,bd];exact mem8) (by rw [bd];exact mem32)
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨fr32,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank',
    List.mem_cons_of_mem _ (.head _),room.fresh dst,?_,?_,?_⟩
  · change s.sp+32 = _
    rw [h.sp,VarField.input,localPtr,bd];rfl
  · change s.sp+40 = _
    rw [h.sp,VarField.cap,localPtr,bd];rfl
  · change s.sp+48 = _
    rw [h.sp,VarField.out,localPtr,bd];rfl

end Quic.FramesOut.ARM64
