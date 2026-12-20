import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86SelectorStore

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

variable {tag : Address}

structure Staging (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : Cpu) (off : Nat)
    (slots : List (Nat × Address)) : Prop where
  active : Active a s off q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) slots
  tagValue : tag.setWidth 32 = sel.word.setWidth 32

def stageStreamLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1163,4,[(.write,cell p b 80,4)]⟩,
   ⟨b.entry+1167,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+1171,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+1176,5,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+1181,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+1186,5,[(.write,cell p b 24,8)]⟩]

theorem stageStream (e : Loaded l a)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ tag t, Path engine os.profile a.b (stageStreamLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1191 ((24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped os.profile a.b (stageStreamLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f0 := h.frame
  have p0 : s.rip = a.b.entry + 1163 := h.pc
  let u1 := inst1163 s
  have loc0 : s.regs.rsp+80 = cell os.profile a.b 80 := by
    change s.regs.rsp+80 = _
    rw [h.sp];rfl
  have r0 := at_inst1163 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.write,s.regs.rsp+80,4)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  let tag := u1.mem.readSize .q (cell os.profile a.b 80)
  obtain ⟨f1,b0,tagValue⟩ := writeSelector e src
  have p1 : u1.rip = a.b.entry + 1167 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1167 u1
  have loc1 : u1.regs.rsp = cell os.profile a.b 0 := by
    change s.regs.rsp = _
    rw [h.sp];simp [cell]
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have r1 := at_inst1167 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have val0 : u1.regs.rdi = BitVec.ofNat 64 job.offset := by
    exact src.offset
  obtain ⟨f2,mem0⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 job.offset) wr0
    (by rw [← loc1,← val0];rfl)
  have b1 := b0.push (i := 0) (w := BitVec.ofNat 64 job.offset) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem0
  have p2 : u2.rip = a.b.entry + 1171 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1171 u2
  have loc2 : u2.regs.rsp+8 = cell os.profile a.b 8 := by
    change s.regs.rsp+8 = _
    rw [h.sp];rfl
  have wr8 := g.cellWrite (i := 8) (by cases os <;> decide)
  have r2 := at_inst1171 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+8,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  have val1 : u2.regs.rsi = finWord job.fin := by
    exact src.fin
  obtain ⟨f3,mem1⟩ := store_at e f2 (t := u3) (w := finWord job.fin) wr8
    (by rw [← loc2,← val1];rfl)
  have b2 := b1.push (i := 8) (w := finWord job.fin) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem1
  have p3 : u3.rip = a.b.entry + 1176 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1176 u3
  have loc3 : u3.regs.rsp+16 = cell os.profile a.b 16 := by
    change s.regs.rsp+16 = _
    rw [h.sp];rfl
  have wr16 := g.cellWrite (i := 16) (by cases os <;> decide)
  have r3 := at_inst1176 (s := u3) e f3 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,u3.regs.rsp+16,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have val2 : u3.regs.rdx = BitVec.ofNat 64 job.count := by
    exact src.count
  obtain ⟨f4,mem2⟩ := store_at e f3 (t := u4) (w := BitVec.ofNat 64 job.count) wr16
    (by rw [← loc3,← val2];rfl)
  have b3 := b2.push (i := 16) (w := BitVec.ofNat 64 job.count) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem2
  have p4 : u4.rip = a.b.entry + 1181 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst1181 u4
  have loc4 : u4.regs.rsp+88 = cell os.profile a.b 88 := by
    change s.regs.rsp+88 = _
    rw [h.sp];rfl
  have rd4 := b3.cellRead (i := 88) (w := a.b.q.slot.toBitVec.setWidth 64) g
    (by simp [stagedSlots,dataSlots,controlSlots])
  have read4 : u4.mem.readSize .q (u4.regs.rsp+88) = a.b.q.slot.toBitVec.setWidth 64 := by
    rw [loc4,Quic.TPWrite.X86_64.read_word _ (cell os.profile a.b 88) (subvalid g.scratch
      (g.frameWord (off := 88) (by cases os <;> decide) (by decide)))]
    exact b3.value 88 _ (by simp [stagedSlots,dataSlots,controlSlots])
  have r4 := at_inst1181 (s := u4) e f4 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.read,u4.regs.rsp+88,8)]⟩] u4 u5 at r4
  rw [p4,loc4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 1186 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst1186 u5
  have loc5 : u5.regs.rsp+24 = cell os.profile a.b 24 := by
    change s.regs.rsp+24 = _
    rw [h.sp];rfl
  have wr24 := g.cellWrite (i := 24) (by cases os <;> decide)
  have r5 := at_inst1186 (s := u5) e f5 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,u5.regs.rsp+24,8)]⟩] u5 u6 at r5
  rw [p5,loc5] at r5
  have val3 : u5.regs.rax = a.b.q.slot.toBitVec.setWidth 64 := by
    exact read4
  obtain ⟨f6,mem3⟩ := store_at e f5 (t := u6) (w := a.b.q.slot.toBitVec.setWidth 64) wr24
    (by rw [← loc5,← val3];rfl)
  have b4 := b3.push (i := 24) (w := a.b.q.slot.toBitVec.setWidth 64) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem3
  have p6 : u6.rip = a.b.entry + 1191 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨tag,u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,b4,tagValue⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1163) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 80,4)) (selectorWrite g))) ?_
  refine Scoped.cons (g.observed (d := 1167) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 0,8)) wr0)) ?_
  refine Scoped.cons (g.observed (d := 1171) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 8,8)) wr8)) ?_
  refine Scoped.cons (g.observed (d := 1176) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 16,8)) wr16)) ?_
  refine Scoped.cons (g.observed (d := 1181) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cell os.profile a.b 88,8)) rd4)) ?_
  refine Scoped.cons (g.observed (d := 1186) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 24,8)) wr24)) ?_
  exact .empty

def stageConnectionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1191,3,[]⟩,
   ⟨b.entry+1194,3,[]⟩,
   ⟨b.entry+1197,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+1202,5,[(.read,cell p b 112,8)]⟩,
   ⟨b.entry+1207,5,[(.write,cell p b 40,8)]⟩]

theorem stageConnection (e : Loaded l a)
    (src : Staging a m q job sel tag s 1191 ((24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageConnectionLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1212 ((40,a.b.gate.spaceFlags.toBitVec)::(32,BitVec.ofNat 64 a.b.connOffset)::(24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag) ∧
      Scoped os.profile a.b (stageConnectionLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f6 := h.frame
  have p6 : s.rip = a.b.entry + 1191 := h.pc
  let u7 := inst1191 s
  have r6 := at_inst1191 (s := s) e f6 h.live p6
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry + 1194 := by
    change s.rip + 3 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1194 u7
  have r7 := at_inst1194 (s := u7) e f7 h.live p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.rip = a.b.entry + 1197 := by
    change u7.rip + 3 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst1197 u8
  have loc8 : u8.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have wr32 := g.cellWrite (i := 32) (by cases os <;> decide)
  have r8 := at_inst1197 (s := u8) e f8 h.live p8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,5,[(.write,u8.regs.rsp+32,8)]⟩] u8 u9 at r8
  rw [p8,loc8] at r8
  have val4 : u8.regs.rax = BitVec.ofNat 64 a.b.connOffset := by
    change s.regs.rbx - s.regs.r15 = _
    rw [h.connection,h.arena]
    exact connDelta a.b
  obtain ⟨f9,mem4⟩ := store_at e f8 (t := u9) (w := BitVec.ofNat 64 a.b.connOffset) wr32
    (by rw [← loc8,← val4];rfl)
  have b5 := bank.push (i := 32) (w := BitVec.ofNat 64 a.b.connOffset) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem4
  have p9 : u9.rip = a.b.entry + 1202 := by
    change u8.rip + 5 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst1202 u9
  have loc9 : u9.regs.rsp+112 = cell os.profile a.b 112 := by
    change s.regs.rsp+112 = _
    rw [h.sp];rfl
  have rd9 := b5.cellRead (i := 112) (w := a.b.gate.spaceFlags.toBitVec) g
    (by simp [stagedSlots,dataSlots,controlSlots])
  have read9 : u9.mem.readSize .q (u9.regs.rsp+112) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc9,Quic.TPWrite.X86_64.read_word _ (cell os.profile a.b 112) (subvalid g.scratch
      (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))]
    exact b5.value 112 _ (by simp [stagedSlots,dataSlots,controlSlots])
  have r9 := at_inst1202 (s := u9) e f9 h.live p9
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r9
  change Path engine os.profile a.b [⟨u9.rip,5,[(.read,u9.regs.rsp+112,8)]⟩] u9 u10 at r9
  rw [p9,loc9] at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.rip = a.b.entry + 1207 := by
    change u9.rip + 5 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst1207 u10
  have loc10 : u10.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have wr40 := g.cellWrite (i := 40) (by cases os <;> decide)
  have r10 := at_inst1207 (s := u10) e f10 h.live p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,5,[(.write,u10.regs.rsp+40,8)]⟩] u10 u11 at r10
  rw [p10,loc10] at r10
  have val5 : u10.regs.rax = a.b.gate.spaceFlags.toBitVec := by
    exact read9
  obtain ⟨f11,mem5⟩ := store_at e f10 (t := u11) (w := a.b.gate.spaceFlags.toBitVec) wr40
    (by rw [← loc10,← val5];rfl)
  have b6 := b5.push (i := 40) (w := a.b.gate.spaceFlags.toBitVec) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem5
  have p11 : u11.rip = a.b.entry + 1212 := by
    change u10.rip + 5 = _
    rw [p10,BitVec.add_assoc];rfl
  refine ⟨u11,r6.append (r7.append (r8.append (r9.append (r10)))),
    ⟨⟨f11,p11,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,b6,src.tagValue⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1191) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1194) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1197) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr32)) ?_
  refine Scoped.cons (g.observed (d := 1202) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cell os.profile a.b 112,8)) rd9)) ?_
  refine Scoped.cons (g.observed (d := 1207) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 40,8)) wr40)) ?_
  exact .empty

def stageCapacityLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1212,3,[]⟩,
   ⟨b.entry+1215,3,[]⟩,
   ⟨b.entry+1218,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+1223,3,[]⟩,
   ⟨b.entry+1226,3,[]⟩,
   ⟨b.entry+1229,5,[(.write,cell p b 56,8)]⟩]

theorem stageCapacity (e : Loaded l a)
    (src : Staging a m q job sel tag s 1212 ((40,a.b.gate.spaceFlags.toBitVec)::(32,BitVec.ofNat 64 a.b.connOffset)::(24,a.b.q.slot.toBitVec.setWidth 64)::(16,BitVec.ofNat 64 job.count)::(8,finWord job.fin)::(0,BitVec.ofNat 64 job.offset)::stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageCapacityLog os.profile a.b) s t ∧
      Staging a m q job sel tag t 1234 (requestWords os.profile a.b q job ++ stagedSlots a tag) ∧
      Scoped os.profile a.b (stageCapacityLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f11 := h.frame
  have p11 : s.rip = a.b.entry + 1212 := h.pc
  let u12 := inst1212 s
  have r11 := at_inst1212 (s := s) e f11 h.live p11
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u12 at r11
  rw [p11] at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.rip = a.b.entry + 1215 := by
    change s.rip + 3 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst1215 u12
  have r12 := at_inst1215 (s := u12) e f12 h.live p12
  change Path engine os.profile a.b [⟨u12.rip,3,[]⟩] u12 u13 at r12
  rw [p12] at r12
  have f13 : Framed a u13 := f12
  have p13 : u13.rip = a.b.entry + 1218 := by
    change u12.rip + 3 = _
    rw [p12,BitVec.add_assoc];rfl
  let u14 := inst1218 u13
  have loc13 : u13.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp];rfl
  have wr48 := g.cellWrite (i := 48) (by cases os <;> decide)
  have r13 := at_inst1218 (s := u13) e f13 h.live p13
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r13
  change Path engine os.profile a.b [⟨u13.rip,5,[(.write,u13.regs.rsp+48,8)]⟩] u13 u14 at r13
  rw [p13,loc13] at r13
  have val6 : u13.regs.rax = BitVec.ofNat 64 (q.room a.b.q) := by
    change s.regs.r13 - s.regs.r12 = _
    rw [h.limit,h.cursor]
    exact roomSub data.within.room
  obtain ⟨f14,mem6⟩ := store_at e f13 (t := u14) (w := BitVec.ofNat 64 (q.room a.b.q)) wr48
    (by rw [← loc13,← val6];rfl)
  have b7 := bank.push (i := 48) (w := BitVec.ofNat 64 (q.room a.b.q)) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem6
  have p14 : u14.rip = a.b.entry + 1223 := by
    change u13.rip + 5 = _
    rw [p13,BitVec.add_assoc];rfl
  let u15 := inst1223 u14
  have r14 := at_inst1223 (s := u14) e f14 h.live p14
  change Path engine os.profile a.b [⟨u14.rip,3,[]⟩] u14 u15 at r14
  rw [p14] at r14
  have f15 : Framed a u15 := f14
  have p15 : u15.rip = a.b.entry + 1226 := by
    change u14.rip + 3 = _
    rw [p14,BitVec.add_assoc];rfl
  let u16 := inst1226 u15
  have r15 := at_inst1226 (s := u15) e f15 h.live p15
  change Path engine os.profile a.b [⟨u15.rip,3,[]⟩] u15 u16 at r15
  rw [p15] at r15
  have f16 : Framed a u16 := f15
  have p16 : u16.rip = a.b.entry + 1229 := by
    change u15.rip + 3 = _
    rw [p15,BitVec.add_assoc];rfl
  let u17 := inst1229 u16
  have loc16 : u16.regs.rsp+56 = cell os.profile a.b 56 := by
    change s.regs.rsp+56 = _
    rw [h.sp];rfl
  have wr56 := g.cellWrite (i := 56) (by cases os <;> decide)
  have r16 := at_inst1229 (s := u16) e f16 h.live p16
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r16
  change Path engine os.profile a.b [⟨u16.rip,5,[(.write,u16.regs.rsp+56,8)]⟩] u16 u17 at r16
  rw [p16,loc16] at r16
  have val7 : u16.regs.rax = BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) := by
    change s.regs.r12 &&& 7 = _
    rw [h.cursor];exact g.cursorLow _
  obtain ⟨f17,mem7⟩ := store_at e f16 (t := u17) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) wr56
    (by rw [← loc16,← val7];rfl)
  have b8 := b7.push (i := 56) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) g (by cases os <;> decide) (by decide)
    (by simp [stagedSlots,dataSlots,controlSlots,saved]) mem7
  have p17 : u17.rip = a.b.entry + 1234 := by
    change u16.rip + 5 = _
    rw [p16,BitVec.add_assoc];rfl
  refine ⟨u17,r11.append (r12.append (r13.append (r14.append (r15.append (r16))))),
    ⟨⟨f17,p17,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,by cases os <;> exact b8,src.tagValue⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1212) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1215) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1218) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 48,8)) wr48)) ?_
  refine Scoped.cons (g.observed (d := 1223) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1226) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1229) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 56,8)) wr56)) ?_
  exact .empty

def stageArgumentsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1234,3,[]⟩,
   ⟨b.entry+1237,3,[]⟩,
   ⟨b.entry+1240,3,[]⟩,
   ⟨b.entry+1243,3,[]⟩,
   ⟨b.entry+1246,3,[]⟩,
   ⟨b.entry+1249,4,[]⟩,
   ⟨b.entry+1253,5,[]⟩]

theorem stageArguments (e : Loaded l a)
    (src : Staging a m q job sel tag s 1234 (requestWords os.profile a.b q job ++ stagedSlots a tag))
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (stageArgumentsLog os.profile a.b) s t ∧
      BeforeWriter a m q job sel tag t ∧
      Scoped os.profile a.b (stageArgumentsLog os.profile a.b) := by
  have h := src.active
  have g := e.geometry
  have bank := src.bank
  have f17 := h.frame
  have p17 : s.rip = a.b.entry + 1234 := h.pc
  let u18 := inst1234 s
  have r17 := at_inst1234 (s := s) e f17 h.live p17
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u18 at r17
  rw [p17] at r17
  have f18 : Framed a u18 := f17
  have p18 : u18.rip = a.b.entry + 1237 := by
    change s.rip + 3 = _
    rw [p17,BitVec.add_assoc];rfl
  let u19 := inst1237 u18
  have r18 := at_inst1237 (s := u18) e f18 h.live p18
  change Path engine os.profile a.b [⟨u18.rip,3,[]⟩] u18 u19 at r18
  rw [p18] at r18
  have f19 : Framed a u19 := f18
  have p19 : u19.rip = a.b.entry + 1240 := by
    change u18.rip + 3 = _
    rw [p18,BitVec.add_assoc];rfl
  let u20 := inst1240 u19
  have r19 := at_inst1240 (s := u19) e f19 h.live p19
  change Path engine os.profile a.b [⟨u19.rip,3,[]⟩] u19 u20 at r19
  rw [p19] at r19
  have f20 : Framed a u20 := f19
  have p20 : u20.rip = a.b.entry + 1243 := by
    change u19.rip + 3 = _
    rw [p19,BitVec.add_assoc];rfl
  let u21 := inst1243 u20
  have r20 := at_inst1243 (s := u20) e f20 h.live p20
  change Path engine os.profile a.b [⟨u20.rip,3,[]⟩] u20 u21 at r20
  rw [p20] at r20
  have f21 : Framed a u21 := f20
  have p21 : u21.rip = a.b.entry + 1246 := by
    change u20.rip + 3 = _
    rw [p20,BitVec.add_assoc];rfl
  let u22 := inst1246 u21
  have r21 := at_inst1246 (s := u21) e f21 h.live p21
  change Path engine os.profile a.b [⟨u21.rip,3,[]⟩] u21 u22 at r21
  rw [p21] at r21
  have f22 : Framed a u22 := f21
  have p22 : u22.rip = a.b.entry + 1249 := by
    change u21.rip + 3 = _
    rw [p21,BitVec.add_assoc];rfl
  let u23 := inst1249 u22
  have r22 := at_inst1249 (s := u22) e f22 h.live p22
  change Path engine os.profile a.b [⟨u22.rip,4,[]⟩] u22 u23 at r22
  rw [p22] at r22
  have f23 : Framed a u23 := f22
  have p23 : u23.rip = a.b.entry + 1253 := by
    change u22.rip + 4 = _
    rw [p22,BitVec.add_assoc];rfl
  let u24 := inst1253 u23
  have r23 := at_inst1253 (s := u23) e f23 h.live p23
  change Path engine os.profile a.b [⟨u23.rip,5,[]⟩] u23 u24 at r23
  rw [p23] at r23
  have f24 : Framed a u24 := f23
  have p24 : u24.rip = a.b.entry + 1258 := by
    change u23.rip + 5 = _
    rw [p23,BitVec.add_assoc];rfl
  refine ⟨u24,r17.append (r18.append (r19.append (r20.append (r21.append (r22.append (r23)))))),
    ⟨⟨f24,p24,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,h.arena,h.stream,?_,h.packet,?_,?_,src.tagValue⟩,?_⟩
  · change s.regs.rsp = _
    rw [h.sp,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change s.regs.r12 &&& (-8) = _
    rw [h.cursor];exact g.cursorHigh _
  · change s.regs.rsp+64 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 1234) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1237) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1240) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1243) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1246) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1249) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1253) (by rw [size os];decide) (by decide)
    noAccess) ?_
  exact .empty

end Quic.StreamOut.X86_64
