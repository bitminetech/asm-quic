import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellX86ActionBack

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

def fillStart (j : NoticeSite) := callOffset j.actionCall - 23

def fillLog (p : Profile) (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (fillStart j),5,[(.write,cell p b (actionArg p),8)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+5),5,[(.write,cell p b (actionArg p+8),8)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+10),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+13),5,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (fillStart j+18),5,[]⟩]

theorem fillScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (fillLog os.profile a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (fillStart j)) (by rw [size os];cases j <;> decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b (actionArg os.profile),8)) (show writes os.profile a.b (cell os.profile a.b (actionArg os.profile)) 8 from
      .inr (.inr (g.frameWord (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+5)) (by rw [size os];cases j <;> decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b (actionArg os.profile+8),8)) (show writes os.profile a.b (cell os.profile a.b (actionArg os.profile+8)) 8 from
      .inr (.inr (g.frameWord (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+10)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+13)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+18)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

variable {kind : Address} {n : Nat}

theorem fillAction (e : Loaded l a) (act : Active a s (fillStart j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (space : ActionSpace os.profile slots)
    (tag : s.regs.rdi = kind)
    (len : s.regs.rsi = (BitVec.ofNat 64 n)) :
    ∃ t, Path engine os.profile a.b (fillLog os.profile a.b j) s t ∧ ActionArgs a j t ∧
      Installed os.profile a.b m (bytes t.mem) (argumentSlots os.profile kind n slots) ∧
      t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 := by
  have g := e.geometry
  have low : s.regs.rsp + 64 = cell os.profile a.b (actionArg os.profile) := by
    rw [act.sp];cases os <;> rfl
  have high : s.regs.rsp + 72 = cell os.profile a.b (actionArg os.profile+8) := by
    rw [act.sp];cases os <;> rfl
  have out : s.regs.rsp + 80 = cell os.profile a.b (actionOut os.profile) := by
    rw [act.sp];cases os <;> rfl
  have wr0 := g.cellWrite (i := actionArg os.profile) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := actionArg os.profile+8) (by cases os <;> decide)
  cases j
  · have p0 : s.rip = a.b.entry+111 := act.pc
    let u1 := inst111 s
    have r0 := at_inst111 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+116 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst116 u1
    have r1 := at_inst116 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+121 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst121 u2
    have r2 := at_inst121 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+124 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst124 u3
    have r3 := at_inst124 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+129 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst129 u4
    have r4 := at_inst129 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+134 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+486 := act.pc
    let u1 := inst486 s
    have r0 := at_inst486 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+491 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst491 u1
    have r1 := at_inst491 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+496 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst496 u2
    have r2 := at_inst496 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+499 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst499 u3
    have r3 := at_inst499 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+504 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst504 u4
    have r4 := at_inst504 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+509 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+581 := act.pc
    let u1 := inst581 s
    have r0 := at_inst581 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+586 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst586 u1
    have r1 := at_inst586 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+591 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst591 u2
    have r2 := at_inst591 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+594 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst594 u3
    have r3 := at_inst594 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+599 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst599 u4
    have r4 := at_inst599 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+604 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩

end Quic.ConnTell.X86_64
