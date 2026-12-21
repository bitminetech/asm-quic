import Proofs.QuicOnAckARM64GrowthValues
import Proofs.QuicOnAckARM64PrepareDetect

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

structure GrowthRegs (a : Invocation os) (s : Arm64.State) : Prop where
  conn : reg s 0 = (growthPtr a.b)
  sent : reg s 1 = (sentPtr os.profile a.b)
  size : reg s 2 = (sizePtr os.profile a.b)
  flag : reg s 3 = (underusedPtr os.profile a.b)

def prepareGrowthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+720,4,[(.write,cell p b 8,16)]⟩,
   ⟨b.entry+724,4,[]⟩,
   ⟨b.entry+728,4,[]⟩,
   ⟨b.entry+732,4,[]⟩,
   ⟨b.entry+736,4,[]⟩]

theorem prepareGrowthScope (e : Loaded l a) : Scoped os.profile a.b (prepareGrowthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,16)) (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 724)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 728)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 732)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 736)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareGrowth (e : Loaded l a)
    (h : Indexed a q k m u z n s 720)
    (sent : reg s 1 = row.time) (size : reg s 2 = (row.info &&& 65535)) :
    ∃ t, Path engine os.profile a.b (prepareGrowthLog os.profile a.b) s t ∧
      Active a q t 740 ∧
      Installed os.profile a.b u (bytes t.mem) (growthSlots os.profile row (scanSlots a q k m z n)) ∧
      GrowthRegs a t ∧ reg t 24 = n ∧ reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+720 := act.pc
  have wr0 : writes os.profile a.b (cell os.profile a.b 8) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 16) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have sp0 : u0.sp = a.b.fp os.profile := act.sp
  have r0 := at_inst720 (s := u0) e act.frame act.live p0 al
    (act.frame.write e _ _ (by rw [sp0];exact wr0))
    (act.frame.write e _ _ (by rw [sp0,BitVec.add_assoc];exact wr1))
  let mid := {u0 with mem := u0.mem.write64 (u0.sp+8) (reg u0 1)}
  let u1 := inst720 u0
  change Path engine os.profile a.b [⟨a.b.entry+720,4,[(.write,u0.sp+8,16)]⟩] u0 u1 at r0
  rw [sp0] at r0
  have p1 : u1.pc = a.b.entry+724 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem0⟩ := store_at e act.frame (s := u0) (t := mid) (w := row.time) wr0 (by
    change u0.mem.write64 (u0.sp+8) (reg u0 1) = _
    rw [sp0,sent];rfl)
  obtain ⟨fr2,mem1⟩ := store_at e fr1 (s := mid) (t := u1) (w := row.info &&& 65535) wr1 (by
    change mid.mem.write64 (s.sp+8+8) (reg s 2) = _
    rw [act.sp,size,BitVec.add_assoc];rfl)
  have bank1 := (h.bank e).push g (i := 8) (w := row.time)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem0
  have bank2 := bank1.push g (i := 16) (w := row.info &&& 65535)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem1
  have r1 := at_inst724 (s := u1) e fr2 act.live p1
  let u2 := inst724 u1
  change Path engine os.profile a.b [⟨a.b.entry+724,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+728 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst728 (s := u2) e fr2 act.live p2
  let u3 := inst728 u2
  change Path engine os.profile a.b [⟨a.b.entry+728,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+732 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst732 (s := u3) e fr2 act.live p3
  let u4 := inst732 u3
  change Path engine os.profile a.b [⟨a.b.entry+732,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+736 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst736 (s := u4) e fr2 act.live p4
  let u5 := inst736 u4
  change Path engine os.profile a.b [⟨a.b.entry+736,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+740 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr2,p5,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,
    ?_,⟨?_,?_,?_,?_⟩,h.index,h.sweep.batch,h.sweep.selected⟩
  · cases os <;> exact bank2
  · change reg s 19+2232 = _
    rw [act.connection];rfl
  · change s.sp+8 = _
    rw [act.sp];cases os <;> rfl
  · change s.sp+16 = _
    rw [act.sp];cases os <;> rfl
  · change s.sp+32 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.ARM64
