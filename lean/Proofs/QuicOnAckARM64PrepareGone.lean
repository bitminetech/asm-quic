import Proofs.QuicOnAckARM64RetireOffsets
import Proofs.QuicOnAckGoneArgs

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

def prepareGoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+508,4,[(.write,cell p b 144,16)]⟩,
   ⟨b.entry+512,4,[]⟩,
   ⟨b.entry+516,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry+520,4,[]⟩,
   ⟨b.entry+524,4,[]⟩]

theorem prepareGoneScope (e : Loaded l a) : Scoped os.profile a.b (prepareGoneLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,16)) (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 160,8)) (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareGone (e : Loaded l a) (h : Indexed a q k m u z n s 508)
    (conn : reg s 9 = (BitVec.ofNat 64 a.b.conn))
    (ptr : reg s 0 = v) :
    ∃ t, Path engine os.profile a.b (prepareGoneLog os.profile a.b) s t ∧
      Active a q t 528 ∧
      Installed os.profile a.b u (bytes t.mem) (goneSlots os.profile a.b v (scanSlots a q k m z n)) ∧
      reg t 0 = a.b.arena ∧ reg t 1 = (recordIn os.profile a.b) ∧
      reg t 24 = n ∧ reg t 25 = z.flags ∧ reg t 26 = k.ptr a.b := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+508 := act.pc
  have wr0 : writes os.profile a.b (cell os.profile a.b 144) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr1 : writes os.profile a.b (cell os.profile a.b 152) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wr2 : writes os.profile a.b (cell os.profile a.b 160) 8 := .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst508 (s := u0) e act.frame act.live p0 al
    (act.frame.write e _ _ (by rw [act.sp];exact wr0))
    (act.frame.write e _ _ (by rw [act.sp,BitVec.add_assoc];exact wr1))
  let mid := {s with mem := s.mem.write64 (s.sp+144) (reg s 9)}
  let u1 := inst508 u0
  change Path engine os.profile a.b [⟨a.b.entry+508,4,[(.write,u0.sp+144,16)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+512 := by
    change s.pc+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  obtain ⟨fr1,mem0⟩ := store_at e act.frame (s := s) (t := mid) (w := BitVec.ofNat 64 a.b.conn) wr0 (by
    change s.mem.write64 (s.sp+144) (reg s 9) = _
    rw [act.sp,conn];rfl)
  obtain ⟨fr2,mem1⟩ := store_at e fr1 (s := mid) (t := u1) (w := v) wr1 (by
    change mid.mem.write64 (s.sp+144+8) (reg s 0) = _
    rw [act.sp,ptr,BitVec.add_assoc];rfl)
  have bank1 := (h.bank e).push g (i := 144) (w := BitVec.ofNat 64 a.b.conn)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem0
  have bank2 := bank1.push g (i := 152) (w := v)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem1
  have r1 := at_inst512 (s := u1) e fr2 act.live p1
  let u2 := inst512 u1
  change Path engine os.profile a.b [⟨a.b.entry+512,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+516 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst516 (s := u2) e fr2 act.live p2 al (fr2.write e _ _ (by rw [show u2.sp = a.b.fp os.profile from act.sp];exact wr2))
  let u3 := inst516 u2
  change Path engine os.profile a.b [⟨a.b.entry+516,4,[(.write,u2.sp+160,8)]⟩] u2 u3 at r2
  rw [show u2.sp = a.b.fp os.profile from act.sp] at r2
  have p3 : u3.pc = a.b.entry+520 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨fr3,mem2⟩ := store_at e fr2 (s := u2) (t := u3) (w := 1) wr2 (by
    change u2.mem.write64 (s.sp+160) 1 = _
    rw [act.sp];rfl)
  have bank3 := bank2.push g (i := 160) (w := 1)
    (by cases os <;> decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) mem2
  have r3 := at_inst520 (s := u3) e fr3 act.live p3
  let u4 := inst520 u3
  change Path engine os.profile a.b [⟨a.b.entry+520,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+524 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst524 (s := u4) e fr3 act.live p4
  let u5 := inst524 u4
  change Path engine os.profile a.b [⟨a.b.entry+524,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+528 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr3,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,
    ?_,act.arena,?_,h.index,h.sweep.batch,h.sweep.selected⟩
  · cases os <;> exact bank3
  · change s.sp+144 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.ARM64
