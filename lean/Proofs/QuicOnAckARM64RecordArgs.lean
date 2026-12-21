import Proofs.QuicOnAckARM64CountGuard

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def retireArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+336,4,[]⟩,
   ⟨b.entry+340,4,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry+344,4,[]⟩,
   ⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[]⟩]

theorem retireArgsScope (e : Loaded l a) : Scoped os.profile a.b (retireArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireArgs (e : Loaded l a) (img : RecordImage a) (rest : Children Arm64.State)
    (h : Indexed a q k m u z n s 336)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      ((retireArgsLog os.profile a.b).map Observation.step ++ recordRoute rest.Log a .retire) s t ∧
      Active a q t 360 ∧
      Installed os.profile a.b u (bytes t.mem) ((152,(recordInput a.b u n).word)::scanSlots a q k m z n) ∧
      reg t 24 = n ∧ reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+336 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst336 (s := u0) e act.frame act.live p0
  let u1 := inst336 u0
  change Path engine os.profile a.b [⟨a.b.entry+336,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+340 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have sp1 : u1.sp = a.b.fp os.profile := act.sp
  have r1 := at_inst340 (s := u1) e act.frame act.live p1 al (act.frame.write e _ _ (by rw [sp1];exact wr))
  let u2 := inst340 u1
  change Path engine os.profile a.b [⟨a.b.entry+340,4,[(.write,u1.sp+144,8)]⟩] u1 u2 at r1
  rw [sp1] at r1
  have p2 : u2.pc = a.b.entry+344 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u1) (t := u2) (w := n) wr (by
    change u1.mem.write64 (u1.sp+144) (reg u1 0) = _
    rw [sp1,show reg u1 0 = n from h.index];rfl)
  have bank := (h.bank e).push (i := 144) (w := n) g
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem
  have r2 := at_inst344 (s := u2) e fr act.live p2
  let u3 := inst344 u2
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+348 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst348 (s := u3) e fr act.live p3
  let u4 := inst348 u3
  change Path engine os.profile a.b [⟨a.b.entry+348,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+352 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst352 (s := u4) e fr act.live p4
  let u5 := inst352 u4
  change Path engine os.profile a.b [⟨a.b.entry+352,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+356 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have ready : Active a q u5 356 :=
    ⟨fr,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩
  have arg : reg u5 1 = recordIn os.profile a.b := by
    change s.sp+144 = _
    rw [act.sp];cases os <;> rfl
  have dest : reg u5 2 = recordOut os.profile a.b := by
    change s.sp+152 = _
    rw [act.sp];cases os <;> rfl
  obtain ⟨t,call,back,slots,pos,batch,sel⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .retire scan ready (by cases os <;> exact bank) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved])
    act.connection arg dest
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3.append (r4))))) (retireArgsScope e)) call,back,slots,
    pos.trans h.index,batch.trans h.sweep.batch,sel.trans h.sweep.selected⟩

def growthArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+656,4,[]⟩,
   ⟨b.entry+660,4,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry+664,4,[]⟩,
   ⟨b.entry+668,4,[]⟩,
   ⟨b.entry+672,4,[]⟩]

theorem growthArgsScope (e : Loaded l a) : Scoped os.profile a.b (growthArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthArgs (e : Loaded l a) (img : RecordImage a) (rest : Children Arm64.State)
    (h : Indexed a q k m u z n s 656)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      ((growthArgsLog os.profile a.b).map Observation.step ++ recordRoute rest.Log a .growth) s t ∧
      Active a q t 680 ∧
      Installed os.profile a.b u (bytes t.mem) ((152,(recordInput a.b u n).word)::scanSlots a q k m z n) ∧
      reg t 24 = n ∧ reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+656 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst656 (s := u0) e act.frame act.live p0
  let u1 := inst656 u0
  change Path engine os.profile a.b [⟨a.b.entry+656,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+660 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have sp1 : u1.sp = a.b.fp os.profile := act.sp
  have r1 := at_inst660 (s := u1) e act.frame act.live p1 al (act.frame.write e _ _ (by rw [sp1];exact wr))
  let u2 := inst660 u1
  change Path engine os.profile a.b [⟨a.b.entry+660,4,[(.write,u1.sp+144,8)]⟩] u1 u2 at r1
  rw [sp1] at r1
  have p2 : u2.pc = a.b.entry+664 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u1) (t := u2) (w := n) wr (by
    change u1.mem.write64 (u1.sp+144) (reg u1 0) = _
    rw [sp1,show reg u1 0 = n from h.index];rfl)
  have bank := (h.bank e).push (i := 144) (w := n) g
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem
  have r2 := at_inst664 (s := u2) e fr act.live p2
  let u3 := inst664 u2
  change Path engine os.profile a.b [⟨a.b.entry+664,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+668 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst668 (s := u3) e fr act.live p3
  let u4 := inst668 u3
  change Path engine os.profile a.b [⟨a.b.entry+668,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+672 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst672 (s := u4) e fr act.live p4
  let u5 := inst672 u4
  change Path engine os.profile a.b [⟨a.b.entry+672,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+676 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have ready : Active a q u5 676 :=
    ⟨fr,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩
  have arg : reg u5 1 = recordIn os.profile a.b := by
    change s.sp+144 = _
    rw [act.sp];cases os <;> rfl
  have dest : reg u5 2 = recordOut os.profile a.b := by
    change s.sp+152 = _
    rw [act.sp];cases os <;> rfl
  obtain ⟨t,call,back,slots,pos,batch,sel⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .growth scan ready (by cases os <;> exact bank) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved])
    act.connection arg dest
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3.append (r4))))) (growthArgsScope e)) call,back,slots,
    pos.trans h.index,batch.trans h.sweep.batch,sel.trans h.sweep.selected⟩

end Quic.OnAck.ARM64
