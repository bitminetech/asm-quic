import Proofs.QuicFramesOutARM64AppSites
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

variable {q : Quic.FramesOut.State}

def appSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+972,4,[]⟩,
   ⟨b.entry+976,4,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+980,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+984,4,[]⟩,
   ⟨b.entry+988,4,[]⟩,
   ⟨b.entry+992,4,[(.write,cell p b 16,16)]⟩,
   ⟨b.entry+996,4,[]⟩,
   ⟨b.entry+1000,4,[]⟩,
   ⟨b.entry+1004,4,[]⟩,
   ⟨b.entry+1008,4,[]⟩,
   ⟨b.entry+1012,4,[]⟩]

theorem appSetupScope (e : Loaded l a) : Scoped os.profile a.b (appSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 972)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b a.b.sprec 8 from .inl (by simpa using g.spaceRead (i := 0) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 980)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 984)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 992)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,16)) (.inr (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1000)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1004)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1008)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1012)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appSetup (e : Loaded l a) (h : Active a s 972 q.app.wire.length)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (dv : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (appSetupLog os.profile a.b) s t ∧
      Active a t 1016 q.app.wire.length ∧
      Installed os.profile a.b m (bytes t.mem) (appSlots os.profile a.b q (dataSlots a)) ∧
      reg t 0 = a.b.arena ∧
      reg t 1 = scratchAt os.profile a.b 0 ∧
      reg t 2 = a.b.packet ∧
      reg t 3 = appOutput a.b q.app.wire.length ∧
      reg t 4 = scratchAt os.profile a.b 32 := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have hit : inside a.b.state a.b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 8) (by cases os <;> decide)
  have wr2 := g.cellWrite (i := 16) (by cases os <;> decide)
  have wr3 := g.cellWrite (i := 24) (by cases os <;> decide)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+972 := h.pc
  let u1 := inst972 s
  have r0 := at_inst972 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+972,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+976 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst976 u1
  have r1 := at_inst976 (s := u1) e h.frame h.live p1 (h.frame.read e _ _ (by change reads os.profile a.b (reg s 26) 8;rw [h.sprec];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+976,4,[(.read,reg s 26,8)]⟩] u1 u2 at r1
  rw [h.sprec] at r1
  have p2 : u2.pc = a.b.entry+980 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst980 u2
  have loc0 : u2.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have value0 : reg u2 9 = BitVec.ofNat 64 a.b.connOffset := by
    change reg s 19 - reg s 27 = _
    rw [h.connection,h.arena,delta]
  have loc1 : u2.sp+8 = cell os.profile a.b 8 := by
    change s.sp+8 = _
    rw [h.sp];rfl
  have value1 : reg u2 10 = q.app.gate.spaceFlags.toBitVec := by
    change s.mem.read64 (reg s 26) = _
    rw [h.sprec,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.state hit)]
    exact (bank.arenaWord g hit).trans dv.spaceFlags
  have r2 := at_inst980 (s := u2) e h.frame h.live p2 al (h.frame.write e _ _ (by rw [loc0];exact wr0)) (h.frame.write e _ _ (by rw [loc1];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+980,4,[(.write,u2.sp,16)]⟩] u2 u3 at r2
  rw [loc0] at r2
  let mid0 := {u2 with mem := u2.mem.write64 (u2.sp) (reg u2 9)}
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := mid0) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← value0] <;> rfl)
  have bank0 := bank.push (i := 0) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u3) (w := q.app.gate.spaceFlags.toBitVec) wr1
    (by rw [← loc1,← value1] <;> rfl)
  have bank1 := bank0.push (i := 8) (w := q.app.gate.spaceFlags.toBitVec) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p3 : u3.pc = a.b.entry+984 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst984 u3
  have r3 := at_inst984 (s := u3) e fr1 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+984,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+988 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst988 u4
  have r4 := at_inst988 (s := u4) e fr1 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+988,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+992 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst992 u5
  have loc2 : u5.sp+16 = cell os.profile a.b 16 := by
    change s.sp+16 = _
    rw [h.sp];rfl
  have value2 : reg u5 9 = BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length)) := by
    change reg s 22 - reg s 21 = _
    rw [h.limit,h.cursor,g.appRoomWord dv.room]
  have loc3 : u5.sp+24 = cell os.profile a.b 24 := by
    change s.sp+24 = _
    rw [h.sp];rfl
  have value3 : reg u5 10 = BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8) := by
    change reg s 21 &&& 7 = _
    rw [h.cursor,g.appLow]
  have r5 := at_inst992 (s := u5) e fr1 h.live p5 al (fr1.write e _ _ (by rw [loc2];exact wr2)) (fr1.write e _ _ (by rw [loc3];exact wr3))
  change Path engine os.profile a.b [⟨a.b.entry+992,4,[(.write,u5.sp+16,16)]⟩] u5 u6 at r5
  rw [loc2] at r5
  let mid1 := {u5 with mem := u5.mem.write64 (u5.sp+16) (reg u5 9)}
  obtain ⟨fr2,mem2⟩ := store_at e fr1 (t := mid1) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) wr2
    (by rw [← loc2,← value2] <;> rfl)
  have bank2 := bank1.push (i := 16) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem2
  obtain ⟨fr3,mem3⟩ := store_at e fr2 (t := u6) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) wr3
    (by rw [← loc3,← value3] <;> rfl)
  have bank3 := bank2.push (i := 24) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem3
  have p6 : u6.pc = a.b.entry+996 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst996 u6
  have r6 := at_inst996 (s := u6) e fr3 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+996,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+1000 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1000 u7
  have r7 := at_inst1000 (s := u7) e fr3 h.live p7
  change Path engine os.profile a.b [⟨a.b.entry+1000,4,[]⟩] u7 u8 at r7
  have p8 : u8.pc = a.b.entry+1004 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst1004 u8
  have r8 := at_inst1004 (s := u8) e fr3 h.live p8
  change Path engine os.profile a.b [⟨a.b.entry+1004,4,[]⟩] u8 u9 at r8
  have p9 : u9.pc = a.b.entry+1008 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst1008 u9
  have r9 := at_inst1008 (s := u9) e fr3 h.live p9
  change Path engine os.profile a.b [⟨a.b.entry+1008,4,[]⟩] u9 u10 at r9
  have p10 : u10.pc = a.b.entry+1012 := by
    change u9.pc+4 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst1012 u10
  have r10 := at_inst1012 (s := u10) e fr3 h.live p10
  change Path engine os.profile a.b [⟨a.b.entry+1012,4,[]⟩] u10 u11 at r10
  have p11 : u11.pc = a.b.entry+1016 := by
    change u10.pc+4 = _
    rw [p10,BitVec.add_assoc];rfl
  refine ⟨u11,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10)))))))))),
    ⟨fr3,p11,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,h.arena,?_,h.packet,?_,?_⟩
  · cases os <;> exact bank3
  · change s.sp = _
    rw [h.sp];cases os <;> simp [scratchAt,cell,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile]
  · change reg s 21 &&& (-8) = _
    rw [h.cursor,g.appHigh]
  · change s.sp+32 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.ARM64
