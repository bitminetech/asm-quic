import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellX86ActionSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
      .inr (.inr (.inr (g.frameWord (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+5)) (by rw [size os];cases j <;> decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b (actionArg os.profile+8),8)) (show writes os.profile a.b (cell os.profile a.b (actionArg os.profile+8)) 8 from
      .inr (.inr (.inr (g.frameWord (by cases os <;> decide) (by decide))))))) ?_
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
  · have p0 : s.rip = a.b.entry+116 := act.pc
    let u1 := inst116 s
    have r0 := at_inst116 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+121 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst121 u1
    have r1 := at_inst121 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+126 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst126 u2
    have r2 := at_inst126 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+129 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst129 u3
    have r3 := at_inst129 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+134 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst134 u4
    have r4 := at_inst134 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+139 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+328 := act.pc
    let u1 := inst328 s
    have r0 := at_inst328 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+333 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst333 u1
    have r1 := at_inst333 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+338 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst338 u2
    have r2 := at_inst338 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+341 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst341 u3
    have r3 := at_inst341 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+346 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst346 u4
    have r4 := at_inst346 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+351 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+600 := act.pc
    let u1 := inst600 s
    have r0 := at_inst600 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+605 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst605 u1
    have r1 := at_inst605 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+610 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst610 u2
    have r2 := at_inst610 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+613 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst613 u3
    have r3 := at_inst613 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+618 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst618 u4
    have r4 := at_inst618 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+623 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+725 := act.pc
    let u1 := inst725 s
    have r0 := at_inst725 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+730 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst730 u1
    have r1 := at_inst730 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+735 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst735 u2
    have r2 := at_inst735 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+738 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst738 u3
    have r3 := at_inst738 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+743 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst743 u4
    have r4 := at_inst743 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+748 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+876 := act.pc
    let u1 := inst876 s
    have r0 := at_inst876 (s := s) e act.frame act.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
    rw [p0,low] at r0
    have p1 : u1.rip = a.b.entry+881 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    obtain ⟨f1,m0⟩ := store_at e act.frame (t := u1) (w := kind) wr0
      (by rw [← low,← tag];rfl)
    let u2 := inst881 u1
    have r1 := at_inst881 (s := u1) e f1 act.live p1
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
    change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+72,8)]⟩] u1 u2 at r1
    rw [p1,high] at r1
    have p2 : u2.rip = a.b.entry+886 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 n) wr1
      (by rw [← high,← len];rfl)
    let u3 := inst886 u2
    have r2 := at_inst886 (s := u2) e f2 act.live p2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+889 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst889 u3
    have r3 := at_inst889 (s := u3) e f2 act.live p3
    change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+894 := by
      change u3.rip+5 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst894 u4
    have r4 := at_inst894 (s := u4) e f2 act.live p4
    change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+899 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨⟨f2,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,low,out⟩,
      bank.arguments g space m0 m1,rfl,rfl⟩

end Quic.StreamTell.X86_64
