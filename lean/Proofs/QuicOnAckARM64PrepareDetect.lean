import Proofs.QuicOnAckARM64DetectGate
import Proofs.QuicOnAckDetectPerm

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

def prepareDetectLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+620,4,[]⟩,
   ⟨b.entry+624,4,[(.write,cell p b 8,16)]⟩,
   ⟨b.entry+628,4,[]⟩,
   ⟨b.entry+632,4,[]⟩]

theorem prepareDetectScope (e : Loaded l a) : Scoped os.profile a.b (prepareDetectLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,16)) (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareDetect (e : Loaded l a) (h : Sweep a q k m u z s 620) :
    ∃ t, Path engine os.profile a.b (prepareDetectLog os.profile a.b) s t ∧
      Active a q t 636 ∧
      Installed os.profile a.b u (bytes t.mem) (detectSlots os.profile a.b q.space (localSlots a q k m z)) ∧
      reg t 0 = a.b.arena ∧ reg t 1 = (detectArg os.profile a.b) ∧
      reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+620 := act.pc
  have sub : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    unfold Buffers.connection;rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have r0 := at_inst620 (s := u0) e act.frame act.live p0
  let u1 := inst620 u0
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+624 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have conn : reg u1 9 = BitVec.ofNat 64 a.b.conn := by
    change reg s 19-reg s 27 = _
    rw [act.connection,act.arena,sub]
  have wr0 : writes os.profile a.b (cell os.profile a.b 8) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 16) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have sp1 : u1.sp = a.b.fp os.profile := act.sp
  have r1 := at_inst624 (s := u1) e act.frame act.live p1 al
    (act.frame.write e _ _ (by rw [sp1];exact wr0))
    (act.frame.write e _ _ (by rw [sp1,BitVec.add_assoc];exact wr1))
  let mid := {u1 with mem := u1.mem.write64 (u1.sp+8) (reg u1 9)}
  let u2 := inst624 u1
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[(.write,u1.sp+8,16)]⟩] u1 u2 at r1
  rw [sp1] at r1
  have p2 : u2.pc = a.b.entry+628 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem0⟩ := store_at e act.frame (s := u1) (t := mid) (w := BitVec.ofNat 64 a.b.conn) wr0 (by
    change u1.mem.write64 (u1.sp+8) (reg u1 9) = _
    rw [sp1,conn];rfl)
  obtain ⟨fr2,mem1⟩ := store_at e fr1 (s := mid) (t := u2) (w := q.space) wr1 (by
    change mid.mem.write64 (s.sp+8+8) (reg s 20) = _
    rw [act.sp,act.space,BitVec.add_assoc];rfl)
  have bank1 := h.bank.push g (i := 8) (w := BitVec.ofNat 64 a.b.conn)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) mem0
  have bank2 := bank1.push g (i := 16) (w := q.space)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) mem1
  have r2 := at_inst628 (s := u2) e fr2 act.live p2
  let u3 := inst628 u2
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+632 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst632 (s := u3) e fr2 act.live p3
  let u4 := inst632 u3
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+636 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨fr2,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,
    ?_,act.arena,?_,h.batch,h.selected⟩
  · cases os <;> exact bank2
  · change s.sp+8 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.ARM64
