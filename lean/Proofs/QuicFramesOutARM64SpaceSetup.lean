import Proofs.QuicFramesOutARM64SpaceSites
import Proofs.QuicFramesOutARM64CloseEnd
import Proofs.QuicFramesOutARM64Invoke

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
variable {m : Bytes}

variable {n : Nat}

def space2SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+452,4,[]⟩,
   ⟨b.entry+456,4,[(.write,cell p b 192,8)]⟩,
   ⟨b.entry+460,4,[]⟩,
   ⟨b.entry+464,4,[]⟩]

theorem space2SetupScope (e : Loaded l a) : Scoped os.profile a.b (space2SetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 192,8)) (g.cellWrite (i := 192) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem space2Setup (e : Loaded l a) (h : Active a s 452 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (space2SetupLog os.profile a.b) s t ∧
      Active a t 468 n ∧
      Installed os.profile a.b m (bytes t.mem) ((192,2)::dataSlots a) ∧
      reg t 0 = (cell os.profile a.b 192) ∧
      reg t 1 = (cell os.profile a.b 200) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 192) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 452 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst452 s
  have r0 := at_inst452 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 456 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst456 u1
  have loc : u1.sp+192 = cell os.profile a.b 192 := by
    change s.sp+192 = _
    rw [h.sp]; rfl
  have r1 := at_inst456 (s := u1) e h.frame h.live p1 al (h.frame.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+456,4,[(.write,u1.sp+192,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨fr,mem⟩ := store_at e h.frame (t := u2) (w := 2) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 192) (w := 2) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 460 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst460 u2
  have r2 := at_inst460 (s := u2) e fr h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry + 464 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst464 u3
  have r3 := at_inst464 (s := u3) e fr h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry + 468 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨fr,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,
    pushed,?_,?_⟩
  · change s.sp+192 = _
    rw [h.sp]; rfl
  · change s.sp+200 = _
    rw [h.sp]; rfl

def space1SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[(.write,cell p b 192,8)]⟩,
   ⟨b.entry+508,4,[]⟩,
   ⟨b.entry+512,4,[]⟩]

theorem space1SetupScope (e : Loaded l a) : Scoped os.profile a.b (space1SetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 192,8)) (g.cellWrite (i := 192) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem space1Setup (e : Loaded l a) (h : Active a s 500 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (space1SetupLog os.profile a.b) s t ∧
      Active a t 516 n ∧
      Installed os.profile a.b m (bytes t.mem) ((192,1)::dataSlots a) ∧
      reg t 0 = (cell os.profile a.b 192) ∧
      reg t 1 = (cell os.profile a.b 200) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 192) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 500 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst500 s
  have r0 := at_inst500 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry + 504 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst504 u1
  have loc : u1.sp+192 = cell os.profile a.b 192 := by
    change s.sp+192 = _
    rw [h.sp]; rfl
  have r1 := at_inst504 (s := u1) e h.frame h.live p1 al (h.frame.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+504,4,[(.write,u1.sp+192,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨fr,mem⟩ := store_at e h.frame (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 192) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 508 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst508 u2
  have r2 := at_inst508 (s := u2) e fr h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+508,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry + 512 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst512 u3
  have r3 := at_inst512 (s := u3) e fr h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+512,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry + 516 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨fr,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,
    pushed,?_,?_⟩
  · change s.sp+192 = _
    rw [h.sp]; rfl
  · change s.sp+200 = _
    rw [h.sp]; rfl

end Quic.FramesOut.ARM64
