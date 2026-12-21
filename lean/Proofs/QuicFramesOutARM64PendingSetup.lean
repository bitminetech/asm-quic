import Proofs.QuicFramesOutARM64PendingSites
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

def pendingSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[]⟩,
   ⟨b.entry+156,4,[]⟩,
   ⟨b.entry+160,4,[]⟩]

theorem pendingSetupScope (e : Loaded l a) : Scoped os.profile a.b (pendingSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pendingSetup (e : Loaded l a) (h : Active a s 140 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (pendingSetupLog os.profile a.b) s t ∧
      Active a t 164 n ∧
      Installed os.profile a.b m (bytes t.mem) (pendingSlots os.profile a.b (dataSlots a)) ∧
      reg t 0 = a.b.arena ∧
      reg t 1 = (scratchAt os.profile a.b 0) ∧
      reg t 2 = (scratchAt os.profile a.b 8) ∧
      reg t 3 = (scratchAt os.profile a.b 16) := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have p0 : s.pc = a.b.entry+140 := h.pc
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 8) (by cases os <;> decide)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst140 s
  have r0 := at_inst140 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+144 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst144 u1
  have loc0 : u1.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have loc1 : u1.sp+8 = cell os.profile a.b 8 := by
    change s.sp+8 = _
    rw [h.sp];rfl
  have value : reg u1 9 = BitVec.ofNat 64 a.b.connOffset := by
    change reg s 19 - reg s 27 = _
    rw [h.connection,h.arena,delta]
  have r1 := at_inst144 (s := u1) e h.frame h.live p1 al (h.frame.write e _ _ (by rw [loc0];exact wr0)) (h.frame.write e _ _ (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+144,4,[(.write,u1.sp,16)]⟩] u1 u2 at r1
  rw [loc0] at r1
  let mid := {u1 with mem := u1.mem.write64 u1.sp (reg u1 9)}
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := mid) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← value] <;> rfl)
  have bank0 := bank.push (i := 0) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u2) (w := 0) wr1
    (by rw [← loc1] <;> rfl)
  have bank1 := bank0.push (i := 8) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p2 : u2.pc = a.b.entry+148 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst148 u2
  have r2 := at_inst148 (s := u2) e fr1 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+148,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+152 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst152 u3
  have r3 := at_inst152 (s := u3) e fr1 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+156 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst156 u4
  have r4 := at_inst156 (s := u4) e fr1 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+160 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst160 u5
  have r5 := at_inst160 (s := u5) e fr1 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+164 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨fr1,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,h.arena,?_,?_,?_⟩
  · cases os <;> exact bank1
  · change s.sp = _
    rw [h.sp];cases os <;> simp [scratchAt,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile,cell]
  · change s.sp+8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp+16 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.ARM64
