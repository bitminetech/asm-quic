import Proofs.QuicAppFramesStage
import Proofs.QuicAppFramesARM64WriterSites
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

variable {q : Quic.AppFrames.State} {c : Control}


variable {m : Bytes} {job : Stream} {next : Address} {xs : List Slot}

structure BeforeWriter (a : Invocation os) (m : Bytes) (q : Quic.AppFrames.State)
    (job : Stream) (next : Address) (s : Arm64.State) : Prop where
  active : Active a s 876 q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ (dataSlots a))
  arena : reg s 0 = a.b.arena
  request : reg s 1 = localPtr os.profile a.b (writerOffset os.profile)
  packet : reg s 2 = a.b.packet
  output : reg s 3 = alignedOutput a.b q.wire.length
  report : reg s 4 = localPtr os.profile a.b (writerOffset os.profile + 40)
  link : reg s 24 = next

def stageLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+824,4,[]⟩,
   ⟨b.entry+828,4,[]⟩,
   ⟨b.entry+832,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+836,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+840,4,[]⟩,
   ⟨b.entry+844,4,[(.write,cell p b 16,16)]⟩,
   ⟨b.entry+848,4,[]⟩,
   ⟨b.entry+852,4,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+856,4,[]⟩,
   ⟨b.entry+860,4,[]⟩,
   ⟨b.entry+864,4,[]⟩,
   ⟨b.entry+868,4,[]⟩,
   ⟨b.entry+872,4,[]⟩]

theorem stageWriter (e : Loaded l a) (h : Active a s 824 q.wire.length)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (link : reg s 24 = next)
    (ptr : reg s 0 = a.b.stream job.source.slot)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q xs) :
    ∃ t, Path engine os.profile a.b (stageLog os.profile a.b) s t ∧
      BeforeWriter a m q job next t ∧ Scoped os.profile a.b (stageLog os.profile a.b) := by
  have g := e.geometry
  have fit : q.wire.length ≤ a.b.q.room := data.room
  have f0 := h.frame
  have p0 : s.pc = a.b.entry+824 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst824 s
  have r0 := at_inst824 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+824,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+828 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst828 u1
  have r1 := at_inst828 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+828,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+832 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst832 u2
  have loc2 : u2.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 8) (by cases os <;> decide)
  have hi2 : u2.sp+8 = cell os.profile a.b 8 := by
    rw [loc2,cell,cell,BitVec.add_assoc];rfl
  have pair2 : writes os.profile a.b (cell os.profile a.b 0) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))
  have r2 := at_inst832 (s := u2) e f2 h.live p2 al (f2.write e _ _ (by rw [loc2];exact wr0)) (f2.write e _ _ (by rw [hi2];exact wr1))
  change Path engine os.profile a.b [⟨a.b.entry+832,4,[(.write,u2.sp,16)]⟩] u2 u3 at r2
  rw [loc2] at r2
  have val0 : reg u2 9 = BitVec.ofNat 64 (a.b.streamOffset job.source.slot) := by
    change reg s 0 - reg s 27 = _
    rw [ptr,h.arena,streamDelta]
  let mid2 := {u2 with mem := u2.mem.write64 (u2.sp) (reg u2 9)}
  obtain ⟨midFrame2,mem0⟩ := store_at e f2 (t := mid2) (w := BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) wr0
    (by rw [← loc2,← val0])
  have b0 := bank.push (i := 0) (w := BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem0
  have val1 : reg u2 10 = BitVec.ofNat 64 a.b.connOffset := by
    change reg s 19 - reg s 27 = _
    rw [h.connection,h.arena,connDelta]
  obtain ⟨f3,mem1⟩ := store_at e midFrame2 (t := u3) (w := BitVec.ofNat 64 a.b.connOffset) wr1
    (by rw [← hi2,← val1];rfl)
  have b1 := b0.push (i := 8) (w := BitVec.ofNat 64 a.b.connOffset) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem1
  have p3 : u3.pc = a.b.entry+836 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst836 u3
  have loc3 : reg u3 26 = a.b.request+8 := by
    change reg s 26 = _
    exact h.space
  have rd : reads os.profile a.b (a.b.request+8) 8 :=
    .inr (.inl (g.requestRead (d := 8) (by decide)))
  have readSpace : u3.mem.read64 (reg u3 26) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc3]
    exact g.spaceValue (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
      (current := u3.mem.read64) (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
      e.fields data b1
  have r3 := at_inst836 (s := u3) e f3 h.live p3 (f3.read e _ _ (by rw [loc3];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+836,4,[(.read,reg u3 26,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+840 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst840 u4
  have r4 := at_inst840 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+840,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+844 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst844 u5
  have loc5 : u5.sp+16 = cell os.profile a.b 16 := by
    change s.sp+16 = _
    rw [h.sp];rfl
  have wr2 := g.cellWrite (i := 16) (by cases os <;> decide)
  have wr3 := g.cellWrite (i := 24) (by cases os <;> decide)
  have hi5 : u5.sp+16+8 = cell os.profile a.b 24 := by
    rw [loc5,cell,cell,BitVec.add_assoc];rfl
  have pair5 : writes os.profile a.b (cell os.profile a.b 16) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))
  have r5 := at_inst844 (s := u5) e f5 h.live p5 al (f5.write e _ _ (by rw [loc5];exact wr2)) (f5.write e _ _ (by rw [hi5];exact wr3))
  change Path engine os.profile a.b [⟨a.b.entry+844,4,[(.write,u5.sp+16,16)]⟩] u5 u6 at r5
  rw [loc5] at r5
  have val2 : reg u5 9 = a.b.gate.spaceFlags.toBitVec := by
    exact readSpace
  let mid5 := {u5 with mem := u5.mem.write64 (u5.sp+16) (reg u5 9)}
  obtain ⟨midFrame5,mem2⟩ := store_at e f5 (t := mid5) (w := a.b.gate.spaceFlags.toBitVec) wr2
    (by rw [← loc5,← val2])
  have b2 := b1.push (i := 16) (w := a.b.gate.spaceFlags.toBitVec) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem2
  have val3 : reg u5 10 = BitVec.ofNat 64 (q.room a.b.q) := by
    change reg s 22 - reg s 21 = _
    rw [h.limit,h.cursor,roomSub fit];rfl
  obtain ⟨f6,mem3⟩ := store_at e midFrame5 (t := u6) (w := BitVec.ofNat 64 (q.room a.b.q)) wr3
    (by rw [← hi5,← val3];rfl)
  have b3 := b2.push (i := 24) (w := BitVec.ofNat 64 (q.room a.b.q)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem3
  have p6 : u6.pc = a.b.entry+848 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst848 u6
  have r6 := at_inst848 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+848,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry+852 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst852 u7
  have loc7 : u7.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];rfl
  have wr4 := g.cellWrite (i := 32) (by cases os <;> decide)
  have r7 := at_inst852 (s := u7) e f7 h.live p7 al (f7.write e _ _ (by rw [loc7];exact wr4))
  change Path engine os.profile a.b [⟨a.b.entry+852,4,[(.write,u7.sp+32,8)]⟩] u7 u8 at r7
  rw [loc7] at r7
  have val4 : reg u7 9 = BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) := by
    change reg s 21 &&& 7 = _
    rw [h.cursor,g.cursorLow]
  obtain ⟨f8,mem4⟩ := store_at e f7 (t := u8) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) wr4
    (by rw [← loc7,← val4];rfl)
  have b4 := b3.push (i := 32) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem4
  have p8 : u8.pc = a.b.entry+856 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst856 u8
  have r8 := at_inst856 (s := u8) e f8 h.live p8
  change Path engine os.profile a.b [⟨a.b.entry+856,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry+860 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst860 u9
  have r9 := at_inst860 (s := u9) e f9 h.live p9
  change Path engine os.profile a.b [⟨a.b.entry+860,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry+864 := by
    change u9.pc+4 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst864 u10
  have r10 := at_inst864 (s := u10) e f10 h.live p10
  change Path engine os.profile a.b [⟨a.b.entry+864,4,[]⟩] u10 u11 at r10
  have f11 : Framed a u11 := f10
  have p11 : u11.pc = a.b.entry+868 := by
    change u10.pc+4 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst868 u11
  have r11 := at_inst868 (s := u11) e f11 h.live p11
  change Path engine os.profile a.b [⟨a.b.entry+868,4,[]⟩] u11 u12 at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.pc = a.b.entry+872 := by
    change u11.pc+4 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst872 u12
  have r12 := at_inst872 (s := u12) e f12 h.live p12
  change Path engine os.profile a.b [⟨a.b.entry+872,4,[]⟩] u12 u13 at r12
  have f13 : Framed a u13 := f12
  have p13 : u13.pc = a.b.entry+876 := by
    change u12.pc+4 = _
    rw [p12,BitVec.add_assoc];rfl
  refine ⟨u13,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12)))))))))))),
    ⟨⟨f13,p13,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,
      ?_,h.arena,?_,h.packet,?_,?_,link⟩,?_⟩
  · cases os <;> exact b4
  · change s.sp+0 = _
    rw [h.sp];cases os <;> rfl
  · change reg s 21 &&& (-8) = _
    rw [h.cursor,g.cursorHigh]
  · change s.sp+40 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 824) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 828) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 832) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 0,16)) pair2)) ?_
  refine Scoped.cons (g.observed (d := 836) (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.request+8,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 840) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 844) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 16,16)) pair5)) ?_
  refine Scoped.cons (g.observed (d := 848) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 852) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr4)) ?_
  refine Scoped.cons (g.observed (d := 856) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 860) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 864) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 868) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 872) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.ARM64
