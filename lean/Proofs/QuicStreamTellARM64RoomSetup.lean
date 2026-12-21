import Proofs.QuicStreamTellARM64RoomSites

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
  reserve : reg s 1 = (cell os.profile a.b (reserveSlot os.profile))
  output : reg s 2 = (cell os.profile a.b (sharedOffset os.profile))

theorem setupRoom (e : Loaded l a) (act : Active a s (roomStart j)) :
    ∃ t, Path engine os.profile a.b (roomSetupLog a.b j) s t ∧
      RoomArgs a j t ∧ t.mem = s.mem ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  have res : s.sp + 120 = cell os.profile a.b (reserveSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have out : s.sp + 96 = cell os.profile a.b (sharedOffset os.profile) := by
    rw [act.sp];cases os <;> rfl
  cases j
  · have p0 : s.pc = a.b.entry+100 := act.pc
    let u1 := inst100 s
    have r0 := at_inst100 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+100,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+104 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst104 u1
    have r1 := at_inst104 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+104,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+108 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst108 u2
    have r2 := at_inst108 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+108,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+112 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+268 := act.pc
    let u1 := inst268 s
    have r0 := at_inst268 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+268,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+272 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst272 u1
    have r1 := at_inst272 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+272,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+276 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst276 u2
    have r2 := at_inst276 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+276,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+280 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+560 := act.pc
    let u1 := inst560 s
    have r0 := at_inst560 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+560,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+564 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst564 u1
    have r1 := at_inst564 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+564,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+568 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst568 u2
    have r2 := at_inst568 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+568,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+572 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+680 := act.pc
    let u1 := inst680 s
    have r0 := at_inst680 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+680,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+684 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst684 u1
    have r1 := at_inst684 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+684,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+688 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst688 u2
    have r2 := at_inst688 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+688,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+692 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+812 := act.pc
    let u1 := inst812 s
    have r0 := at_inst812 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+812,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+816 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst816 u1
    have r1 := at_inst816 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+816,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+820 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst820 u2
    have r2 := at_inst820 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+820,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+824 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.actions,res,out⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.StreamTell.ARM64
