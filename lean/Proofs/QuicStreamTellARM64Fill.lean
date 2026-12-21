import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64ActionSites

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

def fillStart (j : NoticeSite) := callOffset j.actionCall - 20

def fillLog (p : Profile) (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (fillStart j),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+4),4,[(.write,cell p b (actionArg p),16)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+8),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+12),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+16),4,[]⟩]

theorem fillScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (fillLog os.profile a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (fillStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+4)) (by rw [size os];cases j <;> decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b (actionArg os.profile),16)) (show writes os.profile a.b (cell os.profile a.b (actionArg os.profile)) 16 from
      .inr (.inr (.inr (g.frameWord (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+8)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+12)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+16)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

variable {kind : Address} {n : Nat}

theorem fillAction (e : Loaded l a) (act : Active a s (fillStart j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (space : ActionSpace os.profile slots)
    (tag : reg s 0 = kind)
    (len : reg s 1 = (BitVec.ofNat 64 n)) :
    ∃ t, Path engine os.profile a.b (fillLog os.profile a.b j) s t ∧ ActionArgs a j t ∧
      Installed os.profile a.b m (bytes t.mem) (argumentSlots os.profile kind n slots) ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  have g := e.geometry
  have low : s.sp + 128 = cell os.profile a.b (actionArg os.profile) := by
    rw [act.sp];cases os <;> rfl
  have high : s.sp + 128 + 8 = cell os.profile a.b (actionArg os.profile+8) := by
    rw [act.sp,BitVec.add_assoc];cases os <;> rfl
  have out : s.sp + 128 + 16 = cell os.profile a.b (actionOut os.profile) := by
    rw [act.sp,BitVec.add_assoc];cases os <;> rfl
  have wr0 := g.cellWrite (i := actionArg os.profile) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := actionArg os.profile+8) (by cases os <;> decide)
  have can0 := act.frame.write e _ _ wr0
  have can1 := act.frame.write e _ _ wr1
  rw [← low] at can0
  rw [← high] at can1
  cases j
  · have p0 : s.pc = a.b.entry+136 := act.pc
    let u1 := inst136 s
    have r0 := at_inst136 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+136,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+140 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst140 u1
    have r1 := at_inst140 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+144 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst144 u2
    have r2 := at_inst144 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+144,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+148 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst148 u3
    have r3 := at_inst148 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+148,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+152 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst152 u4
    have r4 := at_inst152 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+156 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+328 := act.pc
    let u1 := inst328 s
    have r0 := at_inst328 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+328,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+332 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst332 u1
    have r1 := at_inst332 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+332,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+336 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst336 u2
    have r2 := at_inst336 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+336,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+340 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst340 u3
    have r3 := at_inst340 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+340,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+344 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst344 u4
    have r4 := at_inst344 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+344,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+348 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+596 := act.pc
    let u1 := inst596 s
    have r0 := at_inst596 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+600 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst600 u1
    have r1 := at_inst600 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+600,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+604 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst604 u2
    have r2 := at_inst604 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+604,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+608 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst608 u3
    have r3 := at_inst608 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+608,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+612 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst612 u4
    have r4 := at_inst612 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+612,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+616 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+716 := act.pc
    let u1 := inst716 s
    have r0 := at_inst716 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+716,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+720 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst720 u1
    have r1 := at_inst720 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+720,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+724 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst724 u2
    have r2 := at_inst724 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+724,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+728 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst728 u3
    have r3 := at_inst728 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+728,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+732 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst732 u4
    have r4 := at_inst732 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+732,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+736 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+848 := act.pc
    let u1 := inst848 s
    have r0 := at_inst848 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+848,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+852 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst852 u1
    have r1 := at_inst852 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+852,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+856 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst856 u2
    have r2 := at_inst856 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+856,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+860 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst860 u3
    have r3 := at_inst860 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+860,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+864 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst864 u4
    have r4 := at_inst864 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+864,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+868 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩

end Quic.StreamTell.ARM64
