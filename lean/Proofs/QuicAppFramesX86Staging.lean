import Proofs.QuicAppFramesStage
import Proofs.QuicAppFramesX86WriterSites
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


variable {m : Bytes} {job : Stream} {next : Address} {xs : List Slot}

structure BeforeWriter (a : Invocation os) (m : Bytes) (q : Quic.AppFrames.State)
    (job : Stream) (next : Address) (s : Cpu) : Prop where
  active : Active a s 1008 q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ ((64,next)::dataSlots a))
  arena : s.regs.rdi = a.b.arena
  request : s.regs.rsi = localPtr os.profile a.b (writerOffset os.profile)
  packet : s.regs.rdx = a.b.packet
  output : s.regs.rcx = alignedOutput a.b q.wire.length
  report : s.regs.r8 = localPtr os.profile a.b (writerOffset os.profile + 40)

def stageLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+934,3,[]⟩,
   ⟨b.entry+937,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+942,3,[]⟩,
   ⟨b.entry+945,3,[]⟩,
   ⟨b.entry+948,5,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+953,5,[(.read,cell p b 112,8)]⟩,
   ⟨b.entry+958,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+963,3,[]⟩,
   ⟨b.entry+966,3,[]⟩,
   ⟨b.entry+969,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+974,3,[]⟩,
   ⟨b.entry+977,3,[]⟩,
   ⟨b.entry+980,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+985,3,[]⟩,
   ⟨b.entry+988,5,[]⟩,
   ⟨b.entry+993,3,[]⟩,
   ⟨b.entry+996,3,[]⟩,
   ⟨b.entry+999,4,[]⟩,
   ⟨b.entry+1003,5,[]⟩]

theorem stageWriter (e : Loaded l a) (h : Active a s 934 q.wire.length)
    (bank : Installed os.profile a.b m (bytes s.mem) ((64,next)::dataSlots a))
    (ptr : s.regs.rax = a.b.stream job.source.slot)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q xs) :
    ∃ t, Path engine os.profile a.b (stageLog os.profile a.b) s t ∧
      BeforeWriter a m q job next t ∧ Scoped os.profile a.b (stageLog os.profile a.b) := by
  have g := e.geometry
  have fit : q.wire.length ≤ a.b.q.room := data.room
  have f0 := h.frame
  have p0 : s.rip = a.b.entry+934 := h.pc
  let u1 := inst934 s
  have r0 := at_inst934 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+937 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst937 u1
  have loc1 : u1.regs.rsp+8 = cell os.profile a.b 8 := by
    change s.regs.rsp+8 = _
    rw [h.sp];rfl
  have wr0 := g.cellWrite (i := 8) (by cases os <;> decide)
  have r1 := at_inst937 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have val0 : u1.regs.rax = BitVec.ofNat 64 (a.b.streamOffset job.source.slot) := by
    change s.regs.rax - s.regs.r15 = _
    rw [ptr,h.arena,streamDelta]
  obtain ⟨f2,mem0⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) wr0
    (by rw [← loc1,← val0];rfl)
  have b0 := bank.push (i := 8) (w := BitVec.ofNat 64 (a.b.streamOffset job.source.slot)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem0
  have p2 : u2.rip = a.b.entry+942 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst942 u2
  have r2 := at_inst942 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry+945 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst945 u3
  have r3 := at_inst945 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry+948 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst948 u4
  have loc4 : u4.regs.rsp+16 = cell os.profile a.b 16 := by
    change s.regs.rsp+16 = _
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 16) (by cases os <;> decide)
  have r4 := at_inst948 (s := u4) e f4 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.write,u4.regs.rsp+16,8)]⟩] u4 u5 at r4
  rw [p4,loc4] at r4
  have val1 : u4.regs.rax = BitVec.ofNat 64 a.b.connOffset := by
    change s.regs.rbx - s.regs.r15 = _
    rw [h.connection,h.arena,connDelta]
  obtain ⟨f5,mem1⟩ := store_at e f4 (t := u5) (w := BitVec.ofNat 64 a.b.connOffset) wr1
    (by rw [← loc4,← val1];rfl)
  have b1 := b0.push (i := 16) (w := BitVec.ofNat 64 a.b.connOffset) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem1
  have p5 : u5.rip = a.b.entry+953 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst953 u5
  have loc5 : u5.regs.rsp+112 = cell os.profile a.b 112 := by
    change s.regs.rsp+112 = _
    rw [h.sp];rfl
  have rd := b1.cellRead (i := 112) (w := a.b.gate.spaceFlags.toBitVec) g (by simp [dataSlots])
  have readSpace : u5.mem.readSize .q (u5.regs.rsp+112) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc5,Quic.TPWrite.X86_64.read_word _ (cell os.profile a.b 112) (subvalid g.scratch
      (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))]
    exact b1.value 112 _ (by simp [dataSlots])
  have r5 := at_inst953 (s := u5) e f5 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.read,u5.regs.rsp+112,8)]⟩] u5 u6 at r5
  rw [p5,loc5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry+958 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst958 u6
  have loc6 : u6.regs.rsp+24 = cell os.profile a.b 24 := by
    change s.regs.rsp+24 = _
    rw [h.sp];rfl
  have wr2 := g.cellWrite (i := 24) (by cases os <;> decide)
  have r6 := at_inst958 (s := u6) e f6 h.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,5,[(.write,u6.regs.rsp+24,8)]⟩] u6 u7 at r6
  rw [p6,loc6] at r6
  have val2 : u6.regs.rax = a.b.gate.spaceFlags.toBitVec := by
    exact readSpace
  obtain ⟨f7,mem2⟩ := store_at e f6 (t := u7) (w := a.b.gate.spaceFlags.toBitVec) wr2
    (by rw [← loc6,← val2];rfl)
  have b2 := b1.push (i := 24) (w := a.b.gate.spaceFlags.toBitVec) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem2
  have p7 : u7.rip = a.b.entry+963 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst963 u7
  have r7 := at_inst963 (s := u7) e f7 h.live p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.rip = a.b.entry+966 := by
    change u7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst966 u8
  have r8 := at_inst966 (s := u8) e f8 h.live p8
  change Path engine os.profile a.b [⟨u8.rip,3,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.rip = a.b.entry+969 := by
    change u8.rip+3 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst969 u9
  have loc9 : u9.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have wr3 := g.cellWrite (i := 32) (by cases os <;> decide)
  have r9 := at_inst969 (s := u9) e f9 h.live p9
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r9
  change Path engine os.profile a.b [⟨u9.rip,5,[(.write,u9.regs.rsp+32,8)]⟩] u9 u10 at r9
  rw [p9,loc9] at r9
  have val3 : u9.regs.rax = BitVec.ofNat 64 (q.room a.b.q) := by
    change s.regs.r13 - s.regs.r12 = _
    rw [h.limit,h.cursor,roomSub fit];rfl
  obtain ⟨f10,mem3⟩ := store_at e f9 (t := u10) (w := BitVec.ofNat 64 (q.room a.b.q)) wr3
    (by rw [← loc9,← val3];rfl)
  have b3 := b2.push (i := 32) (w := BitVec.ofNat 64 (q.room a.b.q)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem3
  have p10 : u10.rip = a.b.entry+974 := by
    change u9.rip+5 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst974 u10
  have r10 := at_inst974 (s := u10) e f10 h.live p10
  change Path engine os.profile a.b [⟨u10.rip,3,[]⟩] u10 u11 at r10
  rw [p10] at r10
  have f11 : Framed a u11 := f10
  have p11 : u11.rip = a.b.entry+977 := by
    change u10.rip+3 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst977 u11
  have r11 := at_inst977 (s := u11) e f11 h.live p11
  change Path engine os.profile a.b [⟨u11.rip,3,[]⟩] u11 u12 at r11
  rw [p11] at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.rip = a.b.entry+980 := by
    change u11.rip+3 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst980 u12
  have loc12 : u12.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have wr4 := g.cellWrite (i := 40) (by cases os <;> decide)
  have r12 := at_inst980 (s := u12) e f12 h.live p12
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r12
  change Path engine os.profile a.b [⟨u12.rip,5,[(.write,u12.regs.rsp+40,8)]⟩] u12 u13 at r12
  rw [p12,loc12] at r12
  have val4 : u12.regs.rax = BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8) := by
    change s.regs.r12 &&& 7 = _
    rw [h.cursor,g.cursorLow]
  obtain ⟨f13,mem4⟩ := store_at e f12 (t := u13) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) wr4
    (by rw [← loc12,← val4];rfl)
  have b4 := b3.push (i := 40) (w := BitVec.ofNat 64 ((a.b.q.skip+q.wire.length)%8)) g (by cases os <;> decide) (by decide)
    (by simp [dataSlots,saved]) mem4
  have p13 : u13.rip = a.b.entry+985 := by
    change u12.rip+5 = _
    rw [p12,BitVec.add_assoc];rfl
  let u14 := inst985 u13
  have r13 := at_inst985 (s := u13) e f13 h.live p13
  change Path engine os.profile a.b [⟨u13.rip,3,[]⟩] u13 u14 at r13
  rw [p13] at r13
  have f14 : Framed a u14 := f13
  have p14 : u14.rip = a.b.entry+988 := by
    change u13.rip+3 = _
    rw [p13,BitVec.add_assoc];rfl
  let u15 := inst988 u14
  have r14 := at_inst988 (s := u14) e f14 h.live p14
  change Path engine os.profile a.b [⟨u14.rip,5,[]⟩] u14 u15 at r14
  rw [p14] at r14
  have f15 : Framed a u15 := f14
  have p15 : u15.rip = a.b.entry+993 := by
    change u14.rip+5 = _
    rw [p14,BitVec.add_assoc];rfl
  let u16 := inst993 u15
  have r15 := at_inst993 (s := u15) e f15 h.live p15
  change Path engine os.profile a.b [⟨u15.rip,3,[]⟩] u15 u16 at r15
  rw [p15] at r15
  have f16 : Framed a u16 := f15
  have p16 : u16.rip = a.b.entry+996 := by
    change u15.rip+3 = _
    rw [p15,BitVec.add_assoc];rfl
  let u17 := inst996 u16
  have r16 := at_inst996 (s := u16) e f16 h.live p16
  change Path engine os.profile a.b [⟨u16.rip,3,[]⟩] u16 u17 at r16
  rw [p16] at r16
  have f17 : Framed a u17 := f16
  have p17 : u17.rip = a.b.entry+999 := by
    change u16.rip+3 = _
    rw [p16,BitVec.add_assoc];rfl
  let u18 := inst999 u17
  have r17 := at_inst999 (s := u17) e f17 h.live p17
  change Path engine os.profile a.b [⟨u17.rip,4,[]⟩] u17 u18 at r17
  rw [p17] at r17
  have f18 : Framed a u18 := f17
  have p18 : u18.rip = a.b.entry+1003 := by
    change u17.rip+4 = _
    rw [p17,BitVec.add_assoc];rfl
  let u19 := inst1003 u18
  have r18 := at_inst1003 (s := u18) e f18 h.live p18
  change Path engine os.profile a.b [⟨u18.rip,5,[]⟩] u18 u19 at r18
  rw [p18] at r18
  have f19 : Framed a u19 := f18
  have p19 : u19.rip = a.b.entry+1008 := by
    change u18.rip+5 = _
    rw [p18,BitVec.add_assoc];rfl
  refine ⟨u19,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18)))))))))))))))))),
    ⟨⟨f19,p19,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
      ?_,h.arena,?_,h.packet,?_,?_⟩,?_⟩
  · cases os <;> exact b4
  · change s.regs.rsp+8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.r12 &&& (-8) = _
    rw [h.cursor,g.cursorHigh]
  · change s.regs.rsp+48 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 934) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 937) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 8,8)) wr0)) ?_
  refine Scoped.cons (g.observed (d := 942) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 945) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 948) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 16,8)) wr1)) ?_
  refine Scoped.cons (g.observed (d := 953) (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 112,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 958) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 24,8)) wr2)) ?_
  refine Scoped.cons (g.observed (d := 963) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 966) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 969) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr3)) ?_
  refine Scoped.cons (g.observed (d := 974) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 977) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 980) (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 40,8)) wr4)) ?_
  refine Scoped.cons (g.observed (d := 985) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 988) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 993) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 996) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 999) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1003) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.X86_64
