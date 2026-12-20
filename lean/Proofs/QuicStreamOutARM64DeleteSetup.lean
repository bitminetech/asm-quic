import Proofs.QuicStreamOutARM64DeleteSites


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

def deleteSlots (a : Invocation os) := (8,(4 : Address))::(0,0)::dataSlots a

structure BeforeDelete (a : Invocation os) (m : Bytes) (n : Nat) (s : Arm64.State) : Prop where
  active : Active a s (callOffset .remove) n
  bank : Installed os.profile a.b m (bytes s.mem) (deleteSlots a)
  list : reg s 0 = listBase a.b
  arg : reg s 1 = cell os.profile a.b 0

def deleteSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+888,4,[]⟩,
   ⟨b.entry+892,4,[]⟩,
   ⟨b.entry+896,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+900,4,[]⟩]

theorem setupDelete (e : Loaded l a) (h : Active a s 888 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (deleteSetupLog os.profile a.b) s t ∧
      BeforeDelete a m n t ∧ Scoped os.profile a.b (deleteSetupLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 0) (by cases os <;> decide)
  have hi := g.cellWrite (i := 8) (by cases os <;> decide)
  have pair : writes os.profile a.b (cell os.profile a.b 0) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry + 888 := h.pc
  have f0 := h.frame
  let u1 := inst888 s
  have r0 := at_inst888 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+888,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 892 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst892 u1
  have r1 := at_inst892 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+892,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 896 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst896 u2
  have loc2 : u2.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have upper : u2.sp+8 = cell os.profile a.b 8 := by
    rw [loc2];simp [cell]
  have r2 := at_inst896 (s := u2) e f2 h.live p2 al
    (f2.write e _ _ (by rw [loc2];exact wr)) (f2.write e _ _ (by rw [upper];exact hi))
  change Path engine os.profile a.b [⟨a.b.entry+896,4,[(.write,u2.sp,16)]⟩] u2 u3 at r2
  rw [loc2] at r2
  let mid := {u2 with mem := u2.mem.write64 (cell os.profile a.b 0) 0}
  obtain ⟨fmid,mem1⟩ := store_at e f2 (t := mid) (w := 0) wr rfl
  have first := bank.push (i := 0) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem1
  obtain ⟨f3,mem2⟩ := store_at e fmid (t := u3) (w := 4) hi
    (by dsimp only [mid];rw [← loc2,← upper];rfl)
  have pushed := first.push (i := 8) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem2
  have p3 : u3.pc = a.b.entry + 900 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst900 u3
  have r3 := at_inst900 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+900,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 904 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,?_,loc2⟩,?_⟩
  · change reg s 20+128 = _
    rw [h.stream];rfl
  refine Scoped.cons (g.observed (d := 888)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 892)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 896)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,16)) pair)) ?_
  refine Scoped.cons (g.observed (d := 900)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamOut.ARM64
