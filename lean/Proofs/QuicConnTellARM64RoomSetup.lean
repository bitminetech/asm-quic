import Proofs.QuicConnTellARM64Launch
import Proofs.QuicConnTellARM64RoomExecute
import Proofs.QuicConnTellARM64ConnectSites
import Proofs.QuicConnTellARM64EndingSites
import Proofs.QuicConnTellARM64ClosingSites
import Proofs.QuicConnTellNotice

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

def roomStart (j : NoticeSite) := callOffset j.roomCall - 12

def roomSetupLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (roomStart j),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+4),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (roomStart j+8),4,[]⟩]

theorem roomSetupScope (e : Loaded l a) (j : NoticeSite) :
    Scoped os.profile a.b (roomSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (roomStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+4)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+8)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

structure RoomArgs (a : Invocation os) (j : NoticeSite) (s : Arm64.State) : Prop where
  active : Active a s (callOffset j.roomCall)
  actions : reg s 0 = a.b.actions
  reserve : reg s 1 = a.b.reserve
  output : reg s 2 = (cell os.profile a.b (sharedOffset os.profile))

theorem setupRoom (e : Loaded l a) (act : Active a s (roomStart j)) :
    ∃ t, Path engine os.profile a.b (roomSetupLog a.b j) s t ∧
      RoomArgs a j t ∧ t.mem = s.mem ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  have res := act.reserve
  have out : s.sp + 96 = cell os.profile a.b (sharedOffset os.profile) := by
    rw [act.sp];cases os <;> rfl
  cases j
  · let u0 := s
    have p0 : u0.pc = a.b.entry+80 := act.pc
    have r0 := at_inst80 (s := u0) e act.frame act.live p0
    let u1 := inst80 u0
    change Path engine os.profile a.b [⟨a.b.entry+80,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+84 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst84 (s := u1) e act.frame act.live p1
    let u2 := inst84 u1
    change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+88 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst88 (s := u2) e act.frame act.live p2
    let u3 := inst88 u2
    change Path engine os.profile a.b [⟨a.b.entry+88,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+92 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.pc = a.b.entry+420 := act.pc
    have r0 := at_inst420 (s := u0) e act.frame act.live p0
    let u1 := inst420 u0
    change Path engine os.profile a.b [⟨a.b.entry+420,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+424 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst424 (s := u1) e act.frame act.live p1
    let u2 := inst424 u1
    change Path engine os.profile a.b [⟨a.b.entry+424,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+428 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst428 (s := u2) e act.frame act.live p2
    let u3 := inst428 u2
    change Path engine os.profile a.b [⟨a.b.entry+428,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+432 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.pc = a.b.entry+508 := act.pc
    have r0 := at_inst508 (s := u0) e act.frame act.live p0
    let u1 := inst508 u0
    change Path engine os.profile a.b [⟨a.b.entry+508,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+512 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst512 (s := u1) e act.frame act.live p1
    let u2 := inst512 u1
    change Path engine os.profile a.b [⟨a.b.entry+512,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+516 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst516 (s := u2) e act.frame act.live p2
    let u3 := inst516 u2
    change Path engine os.profile a.b [⟨a.b.entry+516,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+520 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.ConnTell.ARM64
