import Proofs.QuicFramesOutX86AppSites
import Proofs.QuicFramesOutX86CloseEnd
import Proofs.QuicFramesOutX86Invoke

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

variable {n : Nat}

variable {q : Quic.FramesOut.State}

def appSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1042,3,[]⟩,
   ⟨b.entry+1045,3,[]⟩,
   ⟨b.entry+1048,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+1053,3,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+1056,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+1061,3,[]⟩,
   ⟨b.entry+1064,3,[]⟩,
   ⟨b.entry+1067,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+1072,3,[]⟩,
   ⟨b.entry+1075,3,[]⟩,
   ⟨b.entry+1078,5,[(.write,cell p b 56,8)]⟩,
   ⟨b.entry+1083,3,[]⟩,
   ⟨b.entry+1086,5,[]⟩,
   ⟨b.entry+1091,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1095,3,[]⟩,
   ⟨b.entry+1098,4,[]⟩,
   ⟨b.entry+1102,5,[]⟩]

theorem appSetupScope (e : Loaded l a) : Scoped os.profile a.b (appSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1042)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1045)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1048)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1053)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b a.b.sprec 8 from .inl (by simpa using g.spaceRead (i := 0) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1056)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1061)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1064)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1067)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (g.cellWrite (i := 48) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1072)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1075)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1078)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 56,8)) (g.cellWrite (i := 56) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1083)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1086)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1091)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (show reads os.profile a.b (cell os.profile a.b 0) 8 from .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1095)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1098)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1102)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appSetup (e : Loaded l a) (h : Active a s 1042 q.app.wire.length)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (dv : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (appSetupLog os.profile a.b) s t ∧
      Active a t 1107 q.app.wire.length ∧
      Installed os.profile a.b m (bytes t.mem) (appSlots os.profile a.b q (dataSlots a)) ∧
      t.regs.rdi = a.b.arena ∧
      t.regs.rsi = scratchAt os.profile a.b 0 ∧
      t.regs.rdx = a.b.packet ∧
      t.regs.rcx = appOutput a.b q.app.wire.length ∧
      t.regs.r8 = scratchAt os.profile a.b 32 := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have hit : inside a.b.state a.b.sprec 8 := by simpa using g.spaceRead (i := 0) (by decide)
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 40) (by cases os <;> decide)
  have wr2 := g.cellWrite (i := 48) (by cases os <;> decide)
  have wr3 := g.cellWrite (i := 56) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry+1042 := h.pc
  let u1 := inst1042 s
  have r0 := at_inst1042 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1045 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1045 u1
  have r1 := at_inst1045 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1048 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1048 u2
  have loc0 : u2.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have value0 : u2.regs.rax = BitVec.ofNat 64 a.b.connOffset := by
    change s.regs.rbx - s.regs.r15 = _
    rw [h.connection,h.arena,delta]
  have r2 := at_inst1048 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+32,8)]⟩] u2 u3 at r2
  rw [p2,loc0] at r2
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u3) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← value0] <;> rfl)
  have bank0 := bank.push (i := 32) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  have p3 : u3.rip = a.b.entry+1053 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst1053 u3
  have r3 := at_inst1053 (s := u3) e fr0 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,3,[(.read,s.regs.r14,8)]⟩] u3 u4 at r3
  rw [p3,h.sprec] at r3
  have p4 : u4.rip = a.b.entry+1056 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst1056 u4
  have loc1 : u4.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have value1 : u4.regs.rax = q.app.gate.spaceFlags.toBitVec := by
    change u3.mem.readSize .q s.regs.r14 = _
    rw [h.sprec,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state hit)]
    exact (bank0.arenaWord g hit).trans dv.spaceFlags
  have r4 := at_inst1056 (s := u4) e fr0 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.write,u4.regs.rsp+40,8)]⟩] u4 u5 at r4
  rw [p4,loc1] at r4
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u5) (w := q.app.gate.spaceFlags.toBitVec) wr1
    (by rw [← loc1,← value1] <;> rfl)
  have bank1 := bank0.push (i := 40) (w := q.app.gate.spaceFlags.toBitVec) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p5 : u5.rip = a.b.entry+1061 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst1061 u5
  have r5 := at_inst1061 (s := u5) e fr1 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+1064 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst1064 u6
  have r6 := at_inst1064 (s := u6) e fr1 h.live p6
  change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+1067 := by
    change u6.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst1067 u7
  have loc2 : u7.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp];rfl
  have value2 : u7.regs.rax = BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length)) := by
    change s.regs.r13 - s.regs.r12 = _
    rw [h.limit,h.cursor,g.appRoomWord dv.room]
  have r7 := at_inst1067 (s := u7) e fr1 h.live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,5,[(.write,u7.regs.rsp+48,8)]⟩] u7 u8 at r7
  rw [p7,loc2] at r7
  obtain ⟨fr2,mem2⟩ := store_at e fr1 (t := u8) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) wr2
    (by rw [← loc2,← value2] <;> rfl)
  have bank2 := bank1.push (i := 48) (w := BitVec.ofNat 64 (1184-(a.b.start+q.app.wire.length))) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem2
  have p8 : u8.rip = a.b.entry+1072 := by
    change u7.rip+5 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst1072 u8
  have r8 := at_inst1072 (s := u8) e fr2 h.live p8
  change Path engine os.profile a.b [⟨u8.rip,3,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have p9 : u9.rip = a.b.entry+1075 := by
    change u8.rip+3 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst1075 u9
  have r9 := at_inst1075 (s := u9) e fr2 h.live p9
  change Path engine os.profile a.b [⟨u9.rip,3,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have p10 : u10.rip = a.b.entry+1078 := by
    change u9.rip+3 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst1078 u10
  have loc3 : u10.regs.rsp+56 = cell os.profile a.b 56 := by
    change s.regs.rsp+56 = _
    rw [h.sp];rfl
  have value3 : u10.regs.rax = BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8) := by
    change s.regs.r12 &&& 7 = _
    rw [h.cursor,g.appLow]
  have r10 := at_inst1078 (s := u10) e fr2 h.live p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,5,[(.write,u10.regs.rsp+56,8)]⟩] u10 u11 at r10
  rw [p10,loc3] at r10
  obtain ⟨fr3,mem3⟩ := store_at e fr2 (t := u11) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) wr3
    (by rw [← loc3,← value3] <;> rfl)
  have bank3 := bank2.push (i := 56) (w := BitVec.ofNat 64 ((a.b.start+q.app.wire.length)%8)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem3
  have p11 : u11.rip = a.b.entry+1083 := by
    change u10.rip+5 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst1083 u11
  have r11 := at_inst1083 (s := u11) e fr3 h.live p11
  change Path engine os.profile a.b [⟨u11.rip,3,[]⟩] u11 u12 at r11
  rw [p11] at r11
  have p12 : u12.rip = a.b.entry+1086 := by
    change u11.rip+3 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst1086 u12
  have r12 := at_inst1086 (s := u12) e fr3 h.live p12
  change Path engine os.profile a.b [⟨u12.rip,5,[]⟩] u12 u13 at r12
  rw [p12] at r12
  have p13 : u13.rip = a.b.entry+1091 := by
    change u12.rip+5 = _
    rw [p12,BitVec.add_assoc];rfl
  let u14 := inst1091 u13
  have ptr : s.regs.rsp = cell os.profile a.b 0 := by rw [h.sp];simp [cell]
  have r13 := at_inst1091 (s := u13) e fr3 h.live p13
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r13
  change Path engine os.profile a.b [⟨u13.rip,4,[(.read,s.regs.rsp,8)]⟩] u13 u14 at r13
  rw [p13,ptr] at r13
  have p14 : u14.rip = a.b.entry+1095 := by
    change u13.rip+4 = _
    rw [p13,BitVec.add_assoc];rfl
  let u15 := inst1095 u14
  have r14 := at_inst1095 (s := u14) e fr3 h.live p14
  change Path engine os.profile a.b [⟨u14.rip,3,[]⟩] u14 u15 at r14
  rw [p14] at r14
  have p15 : u15.rip = a.b.entry+1098 := by
    change u14.rip+3 = _
    rw [p14,BitVec.add_assoc];rfl
  let u16 := inst1098 u15
  have r15 := at_inst1098 (s := u15) e fr3 h.live p15
  change Path engine os.profile a.b [⟨u15.rip,4,[]⟩] u15 u16 at r15
  rw [p15] at r15
  have p16 : u16.rip = a.b.entry+1102 := by
    change u15.rip+4 = _
    rw [p15,BitVec.add_assoc];rfl
  let u17 := inst1102 u16
  have r16 := at_inst1102 (s := u16) e fr3 h.live p16
  change Path engine os.profile a.b [⟨u16.rip,5,[]⟩] u16 u17 at r16
  rw [p16] at r16
  have p17 : u17.rip = a.b.entry+1107 := by
    change u16.rip+5 = _
    rw [p16,BitVec.add_assoc];rfl
  refine ⟨u17,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16)))))))))))))))),
    ⟨fr3,p17,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_,h.arena,?_,?_,?_,?_⟩
  · cases os <;> exact bank3
  · change s.regs.rsp+32 = _
    rw [h.sp];cases os <;> rfl
  · change u11.mem.readSize .q s.regs.rsp = _
    rw [ptr,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.scratch (bank3.aligned 0 a.b.packet
      (by simp [dataSlots])).1)]
    exact bank3.value _ _ (by simp [dataSlots])
  · change s.regs.r12 &&& (-8) = _
    rw [h.cursor,g.appHigh]
  · change s.regs.rsp+64 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.X86_64
