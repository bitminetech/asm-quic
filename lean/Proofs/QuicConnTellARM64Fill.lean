import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellARM64ActionBack

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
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
      .inr (.inr (g.frameWord (by cases os <;> decide) (by decide)))))) ?_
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
  · have p0 : s.pc = a.b.entry+116 := act.pc
    let u1 := inst116 s
    have r0 := at_inst116 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+116,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+120 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst120 u1
    have r1 := at_inst120 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+120,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+124 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst124 u2
    have r2 := at_inst124 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+128 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst128 u3
    have r3 := at_inst128 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+128,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+132 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst132 u4
    have r4 := at_inst132 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+136 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+456 := act.pc
    let u1 := inst456 s
    have r0 := at_inst456 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+456,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+460 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst460 u1
    have r1 := at_inst460 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+460,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+464 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst464 u2
    have r2 := at_inst464 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+468 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst468 u3
    have r3 := at_inst468 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+468,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+472 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst472 u4
    have r4 := at_inst472 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+472,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+476 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+544 := act.pc
    let u1 := inst544 s
    have r0 := at_inst544 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+544,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+548 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst548 u1
    have r1 := at_inst548 (s := u1) e act.frame act.live p1 can0 can1
    change Path engine os.profile a.b [⟨a.b.entry+548,4,[(.write,s.sp+128,16)]⟩] u1 u2 at r1
    rw [low] at r1
    have p2 : u2.pc = a.b.entry+552 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let mid := {u1 with mem := s.mem.write64 (s.sp+128) (reg s 0)}
    obtain ⟨f1,m0⟩ := store_at e (s := s) act.frame (t := mid) (w := kind) wr0
      (by rw [← low,← tag])
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst552 u2
    have r2 := at_inst552 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+552,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+556 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst556 u3
    have r3 := at_inst556 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+556,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+560 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst560 u4
    have r4 := at_inst560 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨a.b.entry+560,4,[]⟩] u4 u5 at r4
    have p5 : u5.pc = a.b.entry+564 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl,rfl,rfl,rfl⟩

end Quic.ConnTell.ARM64
