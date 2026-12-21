import Proofs.QuicPacketBuildFrameSlots
import Proofs.QuicPacketBuildX86FramesSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def framesSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+455,3,[]⟩,
   ⟨b.entry+458,3,[]⟩,
   ⟨b.entry+461,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+466,3,[]⟩,
   ⟨b.entry+469,3,[]⟩,
   ⟨b.entry+472,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+477,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+482,3,[]⟩,
   ⟨b.entry+485,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+490,3,[]⟩,
   ⟨b.entry+493,5,[]⟩,
   ⟨b.entry+498,3,[]⟩,
   ⟨b.entry+501,5,[]⟩]

theorem framesSetupScope (e : Loaded l a) : Scoped os.profile a.b (framesSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 455)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 458)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 461)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (g.cellWrite (i := 48) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 469)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 477)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (g.slotRead (i := 24) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 482)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 485)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 490)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 493)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 498)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 501)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure BeforeFrames (a : Invocation os) (t : Cpu) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 506 a.b.cursor
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) xs gap
  arena : t.regs.rdi = a.b.arena
  request : t.regs.rsi = (scratchAt os.profile a.b 0)
  packet : t.regs.rdx = a.b.packet
  output : t.regs.rcx = a.b.output
  report : t.regs.r8 = (scratchAt os.profile a.b 24)

theorem framesSetup (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : CompleteHeader a s xs gap) :
    ∃ t, Path engine os.profile a.b (framesSetupLog os.profile a.b) s t ∧
      BeforeFrames a t xs gap := by
  have g := e.geometry
  have h := c.active
  obtain ⟨v,w,lead,pn,bank⟩ := c.head.data
  have loc0 : s.regs.rsp+32 = cell os.profile a.b 32 := by rw [h.sp];rfl
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have loc8 : s.regs.rsp+40 = cell os.profile a.b 40 := by rw [h.sp];rfl
  have wr8 := g.cellWrite (i := 40) (by cases os <;> decide)
  have loc16 : s.regs.rsp+48 = cell os.profile a.b 48 := by rw [h.sp];rfl
  have wr16 := g.cellWrite (i := 48) (by cases os <;> decide)
  have val0 : s.regs.rbx-s.regs.r15 = BitVec.ofNat 64 a.b.connOffset := by
    rw [h.connection,h.arena,connDelta]
  have val16 : s.regs.rdx-s.regs.r13 = BitVec.ofNat 64 (frameStart a.b xs gap) := by
    rw [c.dst,h.output,lengthOffset];rfl
  have ptr : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+455 := h.pc
  let u1 := inst455 s
  have r0 := at_inst455 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+458 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst458 u1
  have r1 := at_inst458 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+461 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst461 u2
  have r2 := at_inst461 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,s.regs.rsp+48,8)]⟩] u2 u3 at r2
  rw [p2,loc16] at r2
  obtain ⟨f16,mem16⟩ := store_at e (s := s) h.frame (t := u3) (w := BitVec.ofNat 64 (frameStart a.b xs gap)) wr16
    (by rw [← loc16,← val16];rfl)
  have bank16 := bank.push (i := 48) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem16
  have p3 : u3.rip = a.b.entry+466 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst466 u3
  have r3 := at_inst466 (s := u3) e f16 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+469 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst469 u4
  have r4 := at_inst469 (s := u4) e f16 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+472 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst472 u5
  have r5 := at_inst472 (s := u5) e f16 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,s.regs.rsp+32,8)]⟩] u5 u6 at r5
  rw [p5,loc0] at r5
  obtain ⟨f0,mem0⟩ := store_at e (s := u3) f16 (t := u6) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← val0];rfl)
  have bank0 := bank16.push (i := 32) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem0
  have p6 : u6.rip = a.b.entry+477 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst477 u6
  have r6 := at_inst477 (s := u6) e f0 h.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,5,[(.read,s.regs.rsp+24,8)]⟩] u6 u7 at r6
  rw [p6,ptr] at r6
  have load : u6.mem.readSize .q (s.regs.rsp+24) = a.b.sprec := by
    have read := bank0.drop.drop
    rw [ptr,read_word _ _ (read.cellValid g List.mem_cons_self)]
    exact read.value _ _ List.mem_cons_self
  have val8 : u6.mem.readSize .q (s.regs.rsp+24)-s.regs.r15 = BitVec.ofNat 64 a.b.spaceOffset := by
    rw [load,h.arena,spaceDelta]
  have p7 : u7.rip = a.b.entry+482 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst482 u7
  have r7 := at_inst482 (s := u7) e f0 h.live p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have p8 : u8.rip = a.b.entry+485 := by
    change u7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst485 u8
  have r8 := at_inst485 (s := u8) e f0 h.live p8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,5,[(.write,s.regs.rsp+40,8)]⟩] u8 u9 at r8
  rw [p8,loc8] at r8
  obtain ⟨f8,mem8⟩ := store_at e (s := u6) f0 (t := u9) (w := BitVec.ofNat 64 a.b.spaceOffset) wr8
    (by rw [← loc8,← val8];rfl)
  have bank8 := bank0.push (i := 40) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem8
  have p9 : u9.rip = a.b.entry+490 := by
    change u8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst490 u9
  have r9 := at_inst490 (s := u9) e f8 h.live p9
  change Path engine os.profile a.b [⟨u9.rip,3,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have p10 : u10.rip = a.b.entry+493 := by
    change u9.rip+3 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst493 u10
  have r10 := at_inst493 (s := u10) e f8 h.live p10
  change Path engine os.profile a.b [⟨u10.rip,5,[]⟩] u10 u11 at r10
  rw [p10] at r10
  have p11 : u11.rip = a.b.entry+498 := by
    change u10.rip+5 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst498 u11
  have r11 := at_inst498 (s := u11) e f8 h.live p11
  change Path engine os.profile a.b [⟨u11.rip,3,[]⟩] u11 u12 at r11
  rw [p11] at r11
  have p12 : u12.rip = a.b.entry+501 := by
    change u11.rip+3 = _
    rw [p11,BitVec.add_assoc];rfl
  let u13 := inst501 u12
  have r12 := at_inst501 (s := u12) e f8 h.live p12
  change Path engine os.profile a.b [⟨u12.rip,5,[]⟩] u12 u13 at r12
  rw [p12] at r12
  have p13 : u13.rip = a.b.entry+506 := by
    change u12.rip+5 = _
    rw [p12,BitVec.add_assoc];rfl
  refine ⟨u13,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12)))))))))))),
    ⟨f8,p13,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,
    ⟨c.head.fit,v,w,lead,pn,?_⟩,h.arena,?_,h.packet,h.output,?_⟩
  · have last := bank8.rotate
    cases os <;> exact last
  · change s.regs.rsp+32 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp+56 = _
    rw [h.sp];cases os <;> rfl

end Quic.PacketBuild.X86_64
