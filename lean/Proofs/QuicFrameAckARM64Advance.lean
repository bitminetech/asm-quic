import Proofs.QuicFrameAckARM64FirstRead
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+264,4,[(.read,cell os.profile b 112,16)]⟩,
   ⟨b.entry+268,4,[(.read,cell os.profile b 128,8)]⟩,
   ⟨b.entry+272,4,[]⟩,
   ⟨b.entry+276,4,[]⟩]

theorem firstAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (firstAdvanceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 112,16)) (.inr (.inr (.inr (.inr (g.frameRead (d := 112) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 128,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 128) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstAdvance (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur width value : Address}
    (act : Active a q u0 264)
    (at112 : wordAt (bytes u0.mem) (cell os.profile a.b 112) = width)
    (at120 : wordAt (bytes u0.mem) (cell os.profile a.b 120) = value)
    (at128 : wordAt (bytes u0.mem) (cell os.profile a.b 128) = cur) :
    ∃ t, Path engine os.profile a.b (firstAdvanceLog os a.b) u0 t ∧
      Active a q t 288 ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = cur+width ∧
      reg t 1 = value ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have g := e.geometry
  have p0 := act.pc
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc112 : u0.sp+112 = cell os.profile a.b 112 := congrArg (fun y : Address => y+112) act.sp
  have val112 : u0.mem.read64 (u0.sp+112) = width := by
    rw [loc112,read_word _ _ (g.frameFit (d := 112) (by cases os <;> decide)),at112]
  have loc120 : u0.sp+112+8 = cell os.profile a.b 120 := by
    rw [act.sp,BitVec.add_assoc];rfl
  have val120 : u0.mem.read64 (u0.sp+112+8) = value := by
    rw [loc120,read_word _ _ (g.frameFit (d := 120) (by cases os <;> decide)),at120]
  have loc128 : u0.sp+128 = cell os.profile a.b 128 := congrArg (fun y : Address => y+128) act.sp
  have val128 : u0.mem.read64 (u0.sp+128) = cur := by
    rw [loc128,read_word _ _ (g.frameFit (d := 128) (by cases os <;> decide)),at128]
  have r0 := at_inst264 (s := u0) e act.frame act.live p0 al
    (Framed.read (s := u0) e act.frame _ _ (by change reads os.profile a.b (u0.sp+112) 8;rw [loc112];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 112) (by cases os <;> decide) (by decide))))))))
    (Framed.read (s := u0) e act.frame _ _ (by change reads os.profile a.b (u0.sp+112+8) 8;rw [loc120];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 120) (by cases os <;> decide) (by decide))))))))
  let u1 := inst264 u0
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[(.read,u0.sp+112,16)]⟩] u0 u1 at r0
  rw [loc112] at r0
  have p1 : u1.pc = a.b.entry+268 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst268 (s := u1) e act.frame act.live p1 al
    (Framed.read (s := u1) e act.frame _ _ (by change reads os.profile a.b (u0.sp+128) 8;rw [loc128];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 128) (by cases os <;> decide) (by decide))))))))
  let u2 := inst268 u1
  change Path engine os.profile a.b [⟨a.b.entry+268,4,[(.read,u0.sp+128,8)]⟩] u1 u2 at r1
  rw [loc128] at r1
  have p2 : u2.pc = a.b.entry+272 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst272 (s := u2) e act.frame act.live p2
  let u3 := inst272 u2
  have p3 : u3.pc = a.b.entry+276 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst276 (s := u3) e act.frame act.live p3
  let u4 := inst276 u3
  have p4 : u4.pc = a.b.entry+288 := by
    change u3.pc+12 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨act.frame,p4,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,?_,
    val120,rfl,rfl,rfl,rfl,rfl⟩
  rw [← val112,← val128];rfl

def extraAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+412,4,[(.read,cell os.profile b 136,16)]⟩,
   ⟨b.entry+416,4,[]⟩,
   ⟨b.entry+420,4,[]⟩]

theorem extraAdvanceScope (e : Loaded l a) : Scoped os.profile a.b (extraAdvanceLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 136,16)) (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraAdvance (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur width : Address}
    (act : Active a q u0 412)
    (at136 : wordAt (bytes u0.mem) (cell os.profile a.b 136) = width)
    (at144 : wordAt (bytes u0.mem) (cell os.profile a.b 144) = cur) :
    ∃ t, Path engine os.profile a.b (extraAdvanceLog os a.b) u0 t ∧
      Active a q t 428 ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = cur+width ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have g := e.geometry
  have p0 := act.pc
  have al : u0.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have loc136 : u0.sp+136 = cell os.profile a.b 136 := congrArg (fun y : Address => y+136) act.sp
  have val136 : u0.mem.read64 (u0.sp+136) = width := by
    rw [loc136,read_word _ _ (g.frameFit (d := 136) (by cases os <;> decide)),at136]
  have loc144 : u0.sp+136+8 = cell os.profile a.b 144 := by
    rw [act.sp,BitVec.add_assoc];rfl
  have val144 : u0.mem.read64 (u0.sp+136+8) = cur := by
    rw [loc144,read_word _ _ (g.frameFit (d := 144) (by cases os <;> decide)),at144]
  have r0 := at_inst412 (s := u0) e act.frame act.live p0 al
    (Framed.read (s := u0) e act.frame _ _ (by change reads os.profile a.b (u0.sp+136) 8;rw [loc136];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by cases os <;> decide) (by decide))))))))
    (Framed.read (s := u0) e act.frame _ _ (by change reads os.profile a.b (u0.sp+136+8) 8;rw [loc144];exact (.inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide))))))))
  let u1 := inst412 u0
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[(.read,u0.sp+136,16)]⟩] u0 u1 at r0
  rw [loc136] at r0
  have p1 : u1.pc = a.b.entry+416 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst416 (s := u1) e act.frame act.live p1
  let u2 := inst416 u1
  have p2 : u2.pc = a.b.entry+420 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst420 (s := u2) e act.frame act.live p2
  let u3 := inst420 u2
  have p3 : u3.pc = a.b.entry+428 := by
    change u2.pc+8 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),
    ⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,?_,
    rfl,rfl,rfl,rfl,rfl⟩
  rw [← val136,← val144,BitVec.add_comm];rfl

end Quic.FrameAck.ARM64
