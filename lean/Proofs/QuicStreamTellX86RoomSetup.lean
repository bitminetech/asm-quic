import Proofs.QuicStreamTellX86RoomSites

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

def roomStart (j : NoticeSite) := callOffset j.roomCall - 13

def roomSetupLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (roomStart j),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+3),5,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+8),5,[]⟩]

theorem roomSetupScope (e : Loaded l a) (j : NoticeSite) :
    Scoped os.profile a.b (roomSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (roomStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+3)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+8)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

structure RoomArgs (a : Invocation os) (j : NoticeSite) (s : Cpu) : Prop where
  active : Active a s (callOffset j.roomCall)
  actions : s.regs.rdi = a.b.actions
  reserve : s.regs.rsi = (cell os.profile a.b (reserveSlot os.profile))
  output : s.regs.rdx = (cell os.profile a.b (sharedOffset os.profile))

theorem setupRoom (e : Loaded l a) (act : Active a s (roomStart j)) :
    ∃ t, Path engine os.profile a.b (roomSetupLog a.b j) s t ∧
      RoomArgs a j t ∧ t.mem = s.mem ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have res : s.regs.rsp + 24 = cell os.profile a.b (reserveSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have out : s.regs.rsp + 32 = cell os.profile a.b (sharedOffset os.profile) := by
    rw [act.sp];cases os <;> rfl
  cases j
  · have p0 : s.rip = a.b.entry+73 := act.pc
    let u1 := inst73 s
    have r0 := at_inst73 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+76 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst76 u1
    have r1 := at_inst76 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+81 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst81 u2
    have r2 := at_inst81 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+86 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+257 := act.pc
    let u1 := inst257 s
    have r0 := at_inst257 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+260 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst260 u1
    have r1 := at_inst260 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+265 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst265 u2
    have r2 := at_inst265 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+270 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+557 := act.pc
    let u1 := inst557 s
    have r0 := at_inst557 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+560 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst560 u1
    have r1 := at_inst560 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+565 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst565 u2
    have r2 := at_inst565 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+570 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+682 := act.pc
    let u1 := inst682 s
    have r0 := at_inst682 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+685 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst685 u1
    have r1 := at_inst685 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+690 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst690 u2
    have r2 := at_inst690 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+695 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+833 := act.pc
    let u1 := inst833 s
    have r0 := at_inst833 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+836 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst836 u1
    have r1 := at_inst836 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+841 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst841 u2
    have r2 := at_inst841 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+846 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩

end Quic.StreamTell.X86_64
