import Proofs.QuicStreamTellARM64HandleSites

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

variable {j : HandleSite} {slots : List (Nat × Address)}

def handleStart (j : HandleSite) := callOffset j.call - 12

def handleSetupLog (b : Buffers) (j : HandleSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (handleStart j),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+4),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+8),4,[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : HandleSite) :
    Scoped os.profile a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (handleStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+4)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+8)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

def RecordPointer (j : HandleSite) (s : Arm64.State) (record : Address) : Prop :=
  match j with
  | .dataStream => reg s 25 = record
  | _ => reg s 21 = record

variable {record : Address}

structure HandleArgs (a : Invocation os) (j : HandleSite) (record : Address) (s : Arm64.State) : Prop where
  active : Active a s (callOffset j.call)
  arena : reg s 0 = a.b.arena
  slot : reg s 1 = (j.slot a.b)
  output : reg s 2 = (record+j.field)

theorem setupHandle (e : Loaded l a) (act : Active a s (handleStart j))
    (ptr : RecordPointer j s record) :
    ∃ t, Path engine os.profile a.b (handleSetupLog a.b j) s t ∧
      HandleArgs a j record t ∧ t.mem = s.mem ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  cases j
  · have dst : reg s 21 = record := ptr
    have p0 : s.pc = a.b.entry+176 := act.pc
    let u1 := inst176 s
    have r0 := at_inst176 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+176,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+180 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst180 u1
    have r1 := at_inst180 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+180,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+184 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst184 u2
    have r2 := at_inst184 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+184,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+188 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have dst : reg s 21 = record := ptr
    have p0 : s.pc = a.b.entry+192 := act.pc
    let u1 := inst192 s
    have r0 := at_inst192 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+192,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+196 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst196 u1
    have r1 := at_inst196 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+200 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst200 u2
    have r2 := at_inst200 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+200,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+204 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.connection,
        congrArg (fun v : Address => v + 24) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have dst : reg s 25 = record := ptr
    have p0 : s.pc = a.b.entry+368 := act.pc
    let u1 := inst368 s
    have r0 := at_inst368 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+372 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst372 u1
    have r1 := at_inst372 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+372,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+376 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst376 u2
    have r2 := at_inst376 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+376,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+380 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have dst : reg s 21 = record := ptr
    have p0 : s.pc = a.b.entry+636 := act.pc
    let u1 := inst636 s
    have r0 := at_inst636 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+636,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+640 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst640 u1
    have r1 := at_inst640 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+640,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+644 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst644 u2
    have r2 := at_inst644 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+644,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+648 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have dst : reg s 21 = record := ptr
    have p0 : s.pc = a.b.entry+756 := act.pc
    let u1 := inst756 s
    have r0 := at_inst756 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+756,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+760 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst760 u1
    have r1 := at_inst760 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+760,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+764 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst764 u2
    have r2 := at_inst764 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+764,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+768 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have dst : reg s 21 = record := ptr
    have p0 : s.pc = a.b.entry+888 := act.pc
    let u1 := inst888 s
    have r0 := at_inst888 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+888,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+892 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst892 u1
    have r1 := at_inst892 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+892,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+896 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst896 u2
    have r2 := at_inst896 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+896,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+900 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.StreamTell.ARM64
