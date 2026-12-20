import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutARM64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64RecordSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

def refSlots (a : Invocation os) (c : Control) := (40,a.b.q.slot.toBitVec.setWidth 64)::(32,c.kind)::controlSlots a

def refStart : Control → Nat
  | .reset => 340
  | .stop => 556
  | .credit => 768

structure BeforeRecord (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Control) (s : Arm64.State) : Prop where
  active : Active a s (callOffset (recordCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  kind : reg s 0 = (refKind os.profile a.b)
  generation : reg s 1 = (a.b.stream)
  slot : reg s 2 = (refSlot os.profile a.b)
  packet : reg s 3 = (a.b.packet)

def refSetupLog (p : Profile) (b : Buffers) : Control → List Event
  | .reset =>
    [⟨b.entry+340,4,[]⟩,
     ⟨b.entry+344,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+348,4,[]⟩,
     ⟨b.entry+352,4,[]⟩,
     ⟨b.entry+356,4,[]⟩,
     ⟨b.entry+360,4,[]⟩]
  | .stop =>
    [⟨b.entry+556,4,[]⟩,
     ⟨b.entry+560,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+564,4,[]⟩,
     ⟨b.entry+568,4,[]⟩,
     ⟨b.entry+572,4,[]⟩,
     ⟨b.entry+576,4,[]⟩]
  | .credit =>
    [⟨b.entry+768,4,[]⟩,
     ⟨b.entry+772,4,[(.write,cell p b 32,16)]⟩,
     ⟨b.entry+776,4,[]⟩,
     ⟨b.entry+780,4,[]⟩,
     ⟨b.entry+784,4,[]⟩,
     ⟨b.entry+788,4,[]⟩]

private theorem setup_reset (e : Loaded l a) (h : Active a s 340 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .reset) s t ∧
      BeforeRecord a m n .reset t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .reset) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 340 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst340 s
  have r0 := at_inst340 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+340,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 344 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst344 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst344 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 7}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 7) wr rfl
  have first := bank.push (i := 32) (w := 7) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot : reg u1 25 = a.b.q.slot.toBitVec.setWidth 64 := h.slot
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := a.b.q.slot.toBitVec.setWidth 64) hi
    (by dsimp only [mid];rw [← loc,← upper,← slot];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 348 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst348 u2
  have r2 := at_inst348 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+348,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 352 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst352 u3
  have r3 := at_inst352 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+352,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 356 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst356 u4
  have r4 := at_inst356 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+356,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 360 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst360 u5
  have r5 := at_inst360 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 364 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl),h.stream,upper.trans (show cell os.profile a.b 40 = refSlot os.profile a.b by cases os <;> rfl),h.packet⟩,?_⟩
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_stop (e : Loaded l a) (h : Active a s 556 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .stop) s t ∧
      BeforeRecord a m n .stop t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .stop) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 556 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst556 s
  have r0 := at_inst556 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+556,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 560 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst560 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst560 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+560,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 8}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 8) wr rfl
  have first := bank.push (i := 32) (w := 8) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot : reg u1 25 = a.b.q.slot.toBitVec.setWidth 64 := h.slot
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := a.b.q.slot.toBitVec.setWidth 64) hi
    (by dsimp only [mid];rw [← loc,← upper,← slot];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 564 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst564 u2
  have r2 := at_inst564 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+564,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 568 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst568 u3
  have r3 := at_inst568 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+568,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 572 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst572 u4
  have r4 := at_inst572 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+572,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 576 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst576 u5
  have r5 := at_inst576 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+576,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 580 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl),h.stream,upper.trans (show cell os.profile a.b 40 = refSlot os.profile a.b by cases os <;> rfl),h.packet⟩,?_⟩
  refine Scoped.cons (g.observed (d := 556)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_credit (e : Loaded l a) (h : Active a s 768 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .credit) s t ∧
      BeforeRecord a m n .credit t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .credit) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have p0 : s.pc = a.b.entry + 768 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst768 s
  have r0 := at_inst768 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+768,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 772 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst772 u1
  have loc : u1.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp]; rfl
  have upper : u1.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc,cell,cell,BitVec.add_assoc];rfl
  have r1 := at_inst772 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc];exact wr)) (f1.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+772,4,[(.write,u1.sp+32,16)]⟩] u1 u2 at r1
  rw [loc] at r1
  let mid := {u1 with mem := u1.mem.write64 (cell os.profile a.b 32) 4}
  obtain ⟨fmid,mem1⟩ := store_at e f1 (t := mid) (w := 4) wr rfl
  have first := bank.push (i := 32) (w := 4) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot : reg u1 25 = a.b.q.slot.toBitVec.setWidth 64 := h.slot
  obtain ⟨f2,mem2⟩ := store_at e fmid (t := u2) (w := a.b.q.slot.toBitVec.setWidth 64) hi
    (by dsimp only [mid];rw [← loc,← upper,← slot];rfl)
  have pushed := first.push (i := 40) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem2
  have p2 : u2.pc = a.b.entry + 776 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst776 u2
  have r2 := at_inst776 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+776,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 780 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst780 u3
  have r3 := at_inst780 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+780,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 784 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst784 u4
  have r4 := at_inst784 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+784,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 788 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst788 u5
  have r5 := at_inst788 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+788,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 792 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,loc.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl),h.stream,upper.trans (show cell os.profile a.b 40 = refSlot os.profile a.b by cases os <;> rfl),h.packet⟩,?_⟩
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 780)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 784)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Control) (h : Active a s (refStart c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b c) s t ∧
      BeforeRecord a m n c t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b c) := by
  cases c
  · exact setup_reset e h bank
  · exact setup_stop e h bank
  · exact setup_credit e h bank

end Quic.StreamOut.ARM64
