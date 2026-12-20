import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesARM64RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64RecordSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

def refStart : Recorded → Nat
  | .done => 160
  | .retire => 416
  | .data => 576
  | .streams => 736

def refSetupLog (p : Profile) (b : Buffers) : Recorded → List Event
  | .done =>
    [⟨b.entry+160,4,[]⟩,
     ⟨b.entry+164,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+168,4,[]⟩,
     ⟨b.entry+172,4,[]⟩]
  | .retire =>
    [⟨b.entry+416,4,[]⟩,
     ⟨b.entry+420,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+424,4,[]⟩,
     ⟨b.entry+428,4,[]⟩]
  | .data =>
    [⟨b.entry+576,4,[]⟩,
     ⟨b.entry+580,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+584,4,[]⟩,
     ⟨b.entry+588,4,[]⟩]
  | .streams =>
    [⟨b.entry+736,4,[]⟩,
     ⟨b.entry+740,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+744,4,[]⟩,
     ⟨b.entry+748,4,[]⟩]

private theorem setup_done (e : Loaded l a) (h : Active a s 160 n)
    (pre : Prepared a m s .done) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .done) s t ∧
      BeforeRecord a m n .done t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .done) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 160 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst160 s
  have r0 := at_inst160 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 164 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst164 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst164 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+164,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 6}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 6) wr rfl
  have first := bank.push (i := 32) (w := 6) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := 0) hi
    (by dsimp only [mid];rw [← loc,← upper];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 168 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst168 u2
  have r2 := at_inst168 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 172 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst172 u3
  have r3 := at_inst172 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+172,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 176 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,h.packet,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_retire (e : Loaded l a) (h : Active a s 416 n)
    (pre : Prepared a m s .retire) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .retire) s t ∧
      BeforeRecord a m n .retire t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .retire) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 416 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst416 s
  have r0 := at_inst416 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+416,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 420 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst420 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst420 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+420,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 9}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 9) wr rfl
  have first := bank.push (i := 32) (w := 9) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  have slot : reg u1 24 = a.b.q.sequence.toBitVec := pre.2 rfl
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := a.b.q.sequence.toBitVec) hi
    (by dsimp only [mid];rw [← loc,← upper,← slot];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 424 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst424 u2
  have r2 := at_inst424 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+424,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 428 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst428 u3
  have r3 := at_inst428 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+428,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 432 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,h.packet,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_data (e : Loaded l a) (h : Active a s 576 n)
    (pre : Prepared a m s .data) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .data) s t ∧
      BeforeRecord a m n .data t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .data) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 576 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst576 s
  have r0 := at_inst576 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+576,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 580 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst580 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst580 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+580,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 3}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 3) wr rfl
  have first := bank.push (i := 32) (w := 3) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := 0) hi
    (by dsimp only [mid];rw [← loc,← upper];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 584 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst584 u2
  have r2 := at_inst584 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+584,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 588 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst588 u3
  have r3 := at_inst588 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+588,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 592 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,h.packet,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_streams (e : Loaded l a) (h : Active a s 736 n)
    (pre : Prepared a m s .streams) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .streams) s t ∧
      BeforeRecord a m n .streams t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .streams) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 736 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst736 s
  have r0 := at_inst736 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+736,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 740 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst740 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst740 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+740,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 5}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 5) wr rfl
  have first := bank.push (i := 32) (w := 5) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := 0) hi
    (by dsimp only [mid];rw [← loc,← upper];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 744 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst744 u2
  have r2 := at_inst744 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+744,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 748 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst748 u3
  have r3 := at_inst748 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+748,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 752 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,h.packet,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 736)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 740)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 744)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 748)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Recorded) (h : Active a s (refStart c) n)
    (bank : Prepared a m s c.control) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b c) s t ∧
      BeforeRecord a m n c t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b c) := by
  cases c
  · exact setup_done e h bank
  · exact setup_retire e h bank
  · exact setup_data e h bank
  · exact setup_streams e h bank

end Quic.AppFrames.ARM64
