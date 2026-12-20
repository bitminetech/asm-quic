import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Selected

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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

variable {tag : Address}

structure Staging (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : Arm64.State) (off : Nat)
    (slots : List (Nat × Address)) : Prop where
  active : Active a s off q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) slots
  tagValue : reg s 24 = sel.word

def stageStreamLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1076,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+1080,4,[(.write,cell p b 16,16)]⟩]

theorem stageStream (e : Loaded l a)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ tag t, Path engine os.profile a.b (stageStreamLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1084 ((24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped os.profile a.b (stageStreamLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f0 := h.frame
  have p0 : s.pc = a.b.entry + 1076 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst1076 s
  have loc0 : s.sp = cell os.profile a.b 0 := by
    change s.sp = _
    rw [h.sp];simp [cell]
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have wr8 := g.cellWrite (i := 8) (by cases os <;> decide)
  have hi0 : s.sp+8 = cell os.profile a.b 8 := by
    rw [loc0,cell,cell,BitVec.add_assoc];rfl
  have pair0 : writes os.profile a.b (cell os.profile a.b 0) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))
  have r0 := at_inst1076 (s := s) e f0 h.live p0 al
    (f0.write e _ _ (by rw [loc0];exact wr0)) (f0.write e _ _ (by rw [hi0];exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+1076,4,[(.write,s.sp,16)]⟩] s u1 at r0
  rw [loc0] at r0
  have val0 : reg s 0 = BitVec.ofNat 64 job.offset := by
    exact src.offset
  have val1 : reg s 1 = finWord job.fin := by
    exact src.fin
  let mid0 := {s with mem := s.mem.write64 (s.sp) (reg s 0)}
  obtain ⟨midFrame0,mem0⟩ := store_at e f0 (t := mid0) (w := BitVec.ofNat 64 job.offset) wr0
    (by rw [← loc0,← val0])
  obtain ⟨f1,mem1⟩ := store_at e midFrame0 (t := u1) (w := finWord job.fin) wr8
    (by rw [← hi0,← val1];rfl)
  have b1 := bank.push (i := 0) (w := BitVec.ofNat 64 job.offset) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem0
  have b2 := b1.push (i := 8) (w := finWord job.fin) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem1
  have p1 : u1.pc = a.b.entry + 1080 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1080 u1
  have loc1 : u1.sp+16 = cell os.profile a.b 16 := by
    change s.sp+16 = _
    rw [h.sp];rfl
  have wr16 := g.cellWrite (i := 16) (by cases os <;> decide)
  have wr24 := g.cellWrite (i := 24) (by cases os <;> decide)
  have hi1 : u1.sp+16+8 = cell os.profile a.b 24 := by
    rw [loc1,cell,cell,BitVec.add_assoc];rfl
  have pair16 : writes os.profile a.b (cell os.profile a.b 16) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))
  have r1 := at_inst1080 (s := u1) e f1 h.live p1 al
    (f1.write e _ _ (by rw [loc1];exact wr16)) (f1.write e _ _ (by rw [hi1];exact wr24))
  change Path engine os.profile a.b [⟨a.b.entry+1080,4,[(.write,u1.sp+16,16)]⟩] u1 u2 at r1
  rw [loc1] at r1
  have val2 : reg u1 2 = BitVec.ofNat 64 job.count := by
    exact src.count
  have val3 : reg u1 25 = a.b.q.slot.toBitVec.setWidth 64 := by
    exact h.slot
  let mid1 := {u1 with mem := u1.mem.write64 (u1.sp+16) (reg u1 2)}
  obtain ⟨midFrame1,mem2⟩ := store_at e f1 (t := mid1) (w := BitVec.ofNat 64 job.count) wr16
    (by rw [← loc1,← val2])
  obtain ⟨f2,mem3⟩ := store_at e midFrame1 (t := u2) (w := a.b.q.slot.toBitVec.setWidth 64) wr24
    (by rw [← hi1,← val3];rfl)
  have b3 := b2.push (i := 16) (w := BitVec.ofNat 64 job.count) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem2
  have b4 := b3.push (i := 24) (w := a.b.q.slot.toBitVec.setWidth 64) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem3
  have p2 : u2.pc = a.b.entry + 1084 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨sel.word,u2,r0.append (r1),
    ⟨⟨f2,p2,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,b4,src.tag⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1076) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 0,16)) pair0)) ?_
  refine Scoped.cons (g.observed (d := 1080) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 16,16)) pair16)) ?_
  exact .empty

def stageConnectionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1084,4,[]⟩,
   ⟨b.entry+1088,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+1092,4,[(.write,cell p b 32,16)]⟩]

theorem stageConnection (e : Loaded l a)
    (src : Staging a m q job sel tag s 1084 ((24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageConnectionLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1096 ((40,a.b.gate.spaceFlags.toBitVec)::(32,BitVec.ofNat 64 a.b.connOffset)::(24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped os.profile a.b (stageConnectionLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f2 := h.frame
  have p2 : s.pc = a.b.entry + 1084 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u3 := inst1084 s
  have r2 := at_inst1084 (s := s) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1084,4,[]⟩] s u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 1088 := by
    change s.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1088 u3
  have loc3 : reg u3 26 = a.b.request+16 := by
    change reg s 26 = _
    exact h.space
  have rd3 : reads os.profile a.b (a.b.request+16) 8 :=
    .inr (.inl (g.requestRead (d := 16) (by decide)))
  have read3 : u3.mem.read64 (reg u3 26) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc3]
    exact g.spaceValue (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
      (current := u3.mem.read64) (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
      e.fields data bank
  have r3 := at_inst1088 (s := u3) e f3 h.live p3 (f3.read e _ _ (by rw [loc3];exact rd3))
  change Path engine os.profile a.b [⟨a.b.entry+1088,4,[(.read,reg u3 26,8)]⟩] u3 u4 at r3
  rw [loc3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 1092 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst1092 u4
  have loc4 : u4.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];rfl
  have wr32 := g.cellWrite (i := 32) (by cases os <;> decide)
  have wr40 := g.cellWrite (i := 40) (by cases os <;> decide)
  have hi4 : u4.sp+32+8 = cell os.profile a.b 40 := by
    rw [loc4,cell,cell,BitVec.add_assoc];rfl
  have pair32 : writes os.profile a.b (cell os.profile a.b 32) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))
  have r4 := at_inst1092 (s := u4) e f4 h.live p4 al
    (f4.write e _ _ (by rw [loc4];exact wr32)) (f4.write e _ _ (by rw [hi4];exact wr40))
  change Path engine os.profile a.b [⟨a.b.entry+1092,4,[(.write,u4.sp+32,16)]⟩] u4 u5 at r4
  rw [loc4] at r4
  have val4 : reg u4 9 = BitVec.ofNat 64 a.b.connOffset := by
    change reg s 19 - reg s 27 = _
    rw [h.connection,h.arena]
    exact connDelta a.b
  have val5 : reg u4 10 = a.b.gate.spaceFlags.toBitVec := by
    exact read3
  let mid4 := {u4 with mem := u4.mem.write64 (u4.sp+32) (reg u4 9)}
  obtain ⟨midFrame4,mem4⟩ := store_at e f4 (t := mid4) (w := BitVec.ofNat 64 a.b.connOffset) wr32
    (by rw [← loc4,← val4])
  obtain ⟨f5,mem5⟩ := store_at e midFrame4 (t := u5) (w := a.b.gate.spaceFlags.toBitVec) wr40
    (by rw [← hi4,← val5];rfl)
  have b5 := bank.push (i := 32) (w := BitVec.ofNat 64 a.b.connOffset) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem4
  have b6 := b5.push (i := 40) (w := a.b.gate.spaceFlags.toBitVec) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem5
  have p5 : u5.pc = a.b.entry + 1096 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r2.append (r3.append (r4)),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,b6,src.tagValue⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1084) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1088) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request+16,8)) rd3)) ?_
  refine Scoped.cons (g.observed (d := 1092) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 32,16)) pair32)) ?_
  exact .empty

def stageCapacityLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1096,4,[]⟩,
   ⟨b.entry+1100,4,[]⟩,
   ⟨b.entry+1104,4,[(.write,cell p b 48,16)]⟩]

theorem stageCapacity (e : Loaded l a)
    (src : Staging a m q job sel tag s 1096 ((40,a.b.gate.spaceFlags.toBitVec)::(32,BitVec.ofNat 64 a.b.connOffset)::(24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageCapacityLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1108 (requestWords os.profile a.b q job ++ stagedSlots a tag) ∧
      Scoped os.profile a.b (stageCapacityLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f5 := h.frame
  have p5 : s.pc = a.b.entry + 1096 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u6 := inst1096 s
  have r5 := at_inst1096 (s := s) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+1096,4,[]⟩] s u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 1100 := by
    change s.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst1100 u6
  have r6 := at_inst1100 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+1100,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 1104 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1104 u7
  have loc7 : u7.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp];rfl
  have wr48 := g.cellWrite (i := 48) (by cases os <;> decide)
  have wr56 := g.cellWrite (i := 56) (by cases os <;> decide)
  have hi7 : u7.sp+48+8 = cell os.profile a.b 56 := by
    rw [loc7,cell,cell,BitVec.add_assoc];rfl
  have pair48 : writes os.profile a.b (cell os.profile a.b 48) 16 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide)))))
  have r7 := at_inst1104 (s := u7) e f7 h.live p7 al
    (f7.write e _ _ (by rw [loc7];exact wr48)) (f7.write e _ _ (by rw [hi7];exact wr56))
  change Path engine os.profile a.b [⟨a.b.entry+1104,4,[(.write,u7.sp+48,16)]⟩] u7 u8 at r7
  rw [loc7] at r7
  have val6 : reg u7 9 = BitVec.ofNat 64 (q.room a.b.q) := by
    change reg s 22 - reg s 21 = _
    rw [h.limit,h.cursor]
    exact roomSub data.within.room
  have val7 : reg u7 10 = BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) := by
    change reg s 21 &&& 7 = _
    rw [h.cursor];exact g.cursorLow _
  let mid7 := {u7 with mem := u7.mem.write64 (u7.sp+48) (reg u7 9)}
  obtain ⟨midFrame7,mem6⟩ := store_at e f7 (t := mid7) (w := BitVec.ofNat 64 (q.room a.b.q)) wr48
    (by rw [← loc7,← val6])
  obtain ⟨f8,mem7⟩ := store_at e midFrame7 (t := u8) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) wr56
    (by rw [← hi7,← val7];rfl)
  have b7 := bank.push (i := 48) (w := BitVec.ofNat 64 (q.room a.b.q)) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem6
  have b8 := b7.push (i := 56) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem7
  have p8 : u8.pc = a.b.entry + 1108 := by
    change u7.pc + 4 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r5.append (r6.append (r7)),
    ⟨⟨f8,p8,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,by cases os <;> exact b8,src.tagValue⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1096) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1100) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1104) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 48,16)) pair48)) ?_
  exact .empty

def stageArgumentsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1108,4,[]⟩,
   ⟨b.entry+1112,4,[]⟩,
   ⟨b.entry+1116,4,[]⟩,
   ⟨b.entry+1120,4,[]⟩,
   ⟨b.entry+1124,4,[]⟩,
   ⟨b.entry+1128,4,[]⟩]

theorem stageArguments (e : Loaded l a)
    (src : Staging a m q job sel tag s 1108 (requestWords os.profile a.b q job ++ stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageArgumentsLog os.profile a.b) s t ∧
      BeforeWriter a m q job sel tag t ∧
      Scoped os.profile a.b (stageArgumentsLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f8 := h.frame
  have p8 : s.pc = a.b.entry + 1108 := h.pc
  let u9 := inst1108 s
  have r8 := at_inst1108 (s := s) e f8 h.live p8
  change Path engine os.profile a.b [⟨a.b.entry+1108,4,[]⟩] s u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry + 1112 := by
    change s.pc + 4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst1112 u9
  have r9 := at_inst1112 (s := u9) e f9 h.live p9
  change Path engine os.profile a.b [⟨a.b.entry+1112,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry + 1116 := by
    change u9.pc + 4 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst1116 u10
  have r10 := at_inst1116 (s := u10) e f10 h.live p10
  change Path engine os.profile a.b [⟨a.b.entry+1116,4,[]⟩] u10 u11 at r10
  have f11 : Framed a u11 := f10
  have p11 : u11.pc = a.b.entry + 1120 := by
    change u10.pc + 4 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst1120 u11
  have r11 := at_inst1120 (s := u11) e f11 h.live p11
  change Path engine os.profile a.b [⟨a.b.entry+1120,4,[]⟩] u11 u12 at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.pc = a.b.entry + 1124 := by
    change u11.pc + 4 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst1124 u12
  have r12 := at_inst1124 (s := u12) e f12 h.live p12
  change Path engine os.profile a.b [⟨a.b.entry+1124,4,[]⟩] u12 u13 at r12
  have f13 : Framed a u13 := f12
  have p13 : u13.pc = a.b.entry + 1128 := by
    change u12.pc + 4 = _
    rw [p12,BitVec.add_assoc];rfl
  let u14 := inst1128 u13
  have r13 := at_inst1128 (s := u13) e f13 h.live p13
  change Path engine os.profile a.b [⟨a.b.entry+1128,4,[]⟩] u13 u14 at r13
  have f14 : Framed a u14 := f13
  have p14 : u14.pc = a.b.entry + 1132 := by
    change u13.pc + 4 = _
    rw [p13,BitVec.add_assoc];rfl
  refine ⟨u14,r8.append (r9.append (r10.append (r11.append (r12.append (r13))))),
    ⟨⟨f14,p14,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,h.arena,h.stream,?_,h.packet,?_,?_,src.tagValue⟩,?_⟩
  · change s.sp = _
    rw [h.sp,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change reg s 21 &&& (-8) = _
    rw [h.cursor];exact g.cursorHigh _
  · change s.sp+64 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 1108) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1112) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1116) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1120) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1124) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1128) (by rw [size os];decide) (by decide)
    noAccess) ?_
  exact .empty

end Quic.StreamOut.ARM64
