import Proofs.QuicConnTellX86Launch
import Proofs.QuicConnTellX86RoomExecute
import Proofs.QuicConnTellX86ConnectSites
import Proofs.QuicConnTellX86EndingSites
import Proofs.QuicConnTellX86ClosingSites
import Proofs.QuicConnTellNotice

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

def roomStart (j : NoticeSite) := callOffset j.roomCall - 11

def roomSetupLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (roomStart j),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+3),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+6),5,[]⟩]

theorem roomSetupScope (e : Loaded l a) (j : NoticeSite) :
    Scoped os.profile a.b (roomSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (roomStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+3)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+6)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

structure RoomArgs (a : Invocation os) (j : NoticeSite) (s : Cpu) : Prop where
  active : Active a s (callOffset j.roomCall)
  actions : s.regs.rdi = a.b.actions
  reserve : s.regs.rsi = a.b.reserve
  output : s.regs.rdx = (cell os.profile a.b (sharedOffset os.profile))

theorem setupRoom (e : Loaded l a) (act : Active a s (roomStart j)) :
    ∃ t, Path engine os.profile a.b (roomSetupLog a.b j) s t ∧
      RoomArgs a j t ∧ t.mem = s.mem ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have res := act.reserve
  have out : s.regs.rsp + 32 = cell os.profile a.b (sharedOffset os.profile) := by
    rw [act.sp];cases os <;> rfl
  cases j
  · let u0 := s
    have p0 : u0.rip = a.b.entry+68 := act.pc
    have r0 := at_inst68 (s := u0) e act.frame act.live p0
    let u1 := inst68 u0
    change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+71 := by
      change u0.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst71 (s := u1) e act.frame act.live p1
    let u2 := inst71 u1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+74 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst74 (s := u2) e act.frame act.live p2
    let u3 := inst74 u2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+79 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.rip = a.b.entry+445 := act.pc
    have r0 := at_inst445 (s := u0) e act.frame act.live p0
    let u1 := inst445 u0
    change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+448 := by
      change u0.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst448 (s := u1) e act.frame act.live p1
    let u2 := inst448 u1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+451 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst451 (s := u2) e act.frame act.live p2
    let u3 := inst451 u2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+456 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.rip = a.b.entry+544 := act.pc
    have r0 := at_inst544 (s := u0) e act.frame act.live p0
    let u1 := inst544 u0
    change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+547 := by
      change u0.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst547 (s := u1) e act.frame act.live p1
    let u2 := inst547 u1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+550 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst550 (s := u2) e act.frame act.live p2
    let u3 := inst550 u2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+555 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.actions,res,out⟩,
      rfl,rfl,rfl⟩

end Quic.ConnTell.X86_64
