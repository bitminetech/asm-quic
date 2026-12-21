import Proofs.QuicPacketBuildFrameSlots
import Proofs.QuicPacketBuildARM64FramesSites

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def framesSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+464,4,[]⟩,
   ⟨b.entry+468,4,[]⟩,
   ⟨b.entry+472,4,[]⟩,
   ⟨b.entry+476,4,[(.write,cell p b 0,16)]⟩,
   ⟨b.entry+480,4,[]⟩,
   ⟨b.entry+484,4,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩,
   ⟨b.entry+496,4,[]⟩,
   ⟨b.entry+500,4,[]⟩]

theorem framesSetupScope (e : Loaded l a) : Scoped os.profile a.b (framesSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,16)) (show writes os.profile a.b (cell os.profile a.b 0) 16 from .inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure BeforeFrames (a : Invocation os) (t : Arm64.State) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 504 a.b.cursor
  sprec : reg t 26 = a.b.sprec
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) xs gap
  arena : reg t 0 = a.b.arena
  request : reg t 1 = (scratchAt os.profile a.b 0)
  packet : reg t 2 = a.b.packet
  output : reg t 3 = a.b.output
  report : reg t 4 = (scratchAt os.profile a.b 24)

theorem framesSetup (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : CompleteHeader a s xs gap) :
    ∃ t, Path engine os.profile a.b (framesSetupLog os.profile a.b) s t ∧
      BeforeFrames a t xs gap := by
  have g := e.geometry
  have h := c.active
  obtain ⟨v,w,lead,pn,bank⟩ := c.head.data
  have loc0 : s.sp = cell os.profile a.b 0 := by rw [h.sp];simp [cell]
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have loc8 : s.sp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have wr8 := g.cellWrite (i := 8) (by cases os <;> decide)
  have loc16 : s.sp+16 = cell os.profile a.b 16 := by rw [h.sp];rfl
  have wr16 := g.cellWrite (i := 16) (by cases os <;> decide)
  have val0 : reg s 19-reg s 27 = BitVec.ofNat 64 a.b.connOffset := by
    rw [h.connection,h.arena,connDelta]
  have val16 : reg s 24-reg s 22 = BitVec.ofNat 64 (frameStart a.b xs gap) := by
    rw [c.dst,h.output,lengthOffset];rfl
  have val8 : reg s 26-reg s 27 = BitVec.ofNat 64 a.b.spaceOffset := by
    rw [c.sprec,h.arena,spaceDelta]
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+464 := h.pc
  let u1 := inst464 s
  have r0 := at_inst464 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+468 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst468 u1
  have r1 := at_inst468 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+468,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+472 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst472 u2
  have r2 := at_inst472 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+472,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+476 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst476 u3
  have r3 := at_inst476 (s := u3) e h.frame h.live p3 al (h.frame.write e _ _ (by change writes _ _ s.sp 8;rw [loc0];exact wr0)) (h.frame.write e _ _ (by change writes _ _ (s.sp+8) 8;rw [loc8];exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+476,4,[(.write,s.sp,16)]⟩] u3 u4 at r3
  rw [loc0] at r3
  let mid := {s with mem := s.mem.write64 s.sp (reg s 19-reg s 27)}
  obtain ⟨f0,mem0⟩ := store_at e (s := s) h.frame (t := mid) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← val0])
  have bank0 := bank.push (i := 0) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem0
  obtain ⟨f8,mem8⟩ := store_at e (s := mid) f0 (t := u4) (w := BitVec.ofNat 64 a.b.spaceOffset) wr8
    (by rw [← loc8,← val8];rfl)
  have bank8 := bank0.push (i := 8) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem8
  have p4 : u4.pc = a.b.entry+480 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst480 u4
  have r4 := at_inst480 (s := u4) e f8 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+484 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst484 u5
  have r5 := at_inst484 (s := u5) e f8 h.live p5 al (f8.write e _ _ (by change writes _ _ (s.sp+16) 8;rw [loc16];exact wr16))
  change Path engine os.profile a.b [⟨a.b.entry+484,4,[(.write,s.sp+16,8)]⟩] u5 u6 at r5
  rw [loc16] at r5
  obtain ⟨f16,mem16⟩ := store_at e (s := u4) f8 (t := u6) (w := BitVec.ofNat 64 (frameStart a.b xs gap)) wr16
    (by rw [← loc16,← val16];rfl)
  have bank16 := bank8.push (i := 16) g (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem16
  have p6 : u6.pc = a.b.entry+488 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst488 u6
  have r6 := at_inst488 (s := u6) e f16 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+492 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst492 u7
  have r7 := at_inst492 (s := u7) e f16 h.live p7
  change Path engine os.profile a.b [⟨a.b.entry+492,4,[]⟩] u7 u8 at r7
  have p8 : u8.pc = a.b.entry+496 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst496 u8
  have r8 := at_inst496 (s := u8) e f16 h.live p8
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[]⟩] u8 u9 at r8
  have p9 : u9.pc = a.b.entry+500 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst500 u9
  have r9 := at_inst500 (s := u9) e f16 h.live p9
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[]⟩] u9 u10 at r9
  have p10 : u10.pc = a.b.entry+504 := by
    change u9.pc+4 = _
    rw [p9,BitVec.add_assoc];rfl
  refine ⟨u10,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9))))))))),
    ⟨f16,p10,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,
    ⟨c.head.fit,v,w,lead,pn,?_⟩,h.arena,?_,h.packet,h.output,?_⟩
  · cases os <;> exact bank16
  · change s.sp = _
    rw [h.sp];cases os <;> simp [scratchAt,cell,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile]
  · change s.sp+24 = _
    rw [h.sp];cases os <;> rfl

end Quic.PacketBuild.ARM64
