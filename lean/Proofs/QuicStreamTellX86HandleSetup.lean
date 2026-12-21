import Proofs.QuicStreamTellX86HandleSites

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

variable {j : HandleSite} {slots : List (Nat × Address)}

def handleStart (j : HandleSite) := callOffset j.call - (match j with | .dataStream => 10 | _ => 11)

def handleSetupLog (b : Buffers) (j : HandleSite) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (handleStart j),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+3),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+6),(match j with | .dataStream => 4 | _ => 5),[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : HandleSite) :
    Scoped os.profile a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (handleStart j)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+3)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+6)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  exact .empty

def RecordPointer (j : HandleSite) (s : Cpu) (record : Address) : Prop :=
  match j with
  | .dataStream => s.regs.rax = record
  | _ => s.regs.r12 = record

variable {record : Address}

structure HandleArgs (a : Invocation os) (j : HandleSite) (record : Address) (s : Cpu) : Prop where
  active : Active a s (callOffset j.call)
  arena : s.regs.rdi = a.b.arena
  slot : s.regs.rsi = (j.slot a.b)
  output : s.regs.rdx = (record+j.field)

theorem setupHandle (e : Loaded l a) (act : Active a s (handleStart j))
    (ptr : RecordPointer j s record) :
    ∃ t, Path engine os.profile a.b (handleSetupLog a.b j) s t ∧
      HandleArgs a j record t ∧ t.mem = s.mem ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  cases j
  · have dst : s.regs.r12 = record := ptr
    have p0 : s.rip = a.b.entry+164 := act.pc
    let u1 := inst164 s
    have r0 := at_inst164 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+167 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst167 u1
    have r1 := at_inst167 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+170 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst170 u2
    have r2 := at_inst170 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+175 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl⟩
  · have dst : s.regs.r12 = record := ptr
    have p0 : s.rip = a.b.entry+180 := act.pc
    let u1 := inst180 s
    have r0 := at_inst180 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+183 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst183 u1
    have r1 := at_inst183 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+186 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst186 u2
    have r2 := at_inst186 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+191 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.connection,
        congrArg (fun v : Address => v + 24) dst⟩,
      rfl,rfl,rfl⟩
  · have dst : s.regs.rax = record := ptr
    have p0 : s.rip = a.b.entry+378 := act.pc
    let u1 := inst378 s
    have r0 := at_inst378 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+381 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst381 u1
    have r1 := at_inst381 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+384 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst384 u2
    have r2 := at_inst384 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+388 := by
      change u2.rip+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl⟩
  · have dst : s.regs.r12 = record := ptr
    have p0 : s.rip = a.b.entry+648 := act.pc
    let u1 := inst648 s
    have r0 := at_inst648 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+651 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst651 u1
    have r1 := at_inst651 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+654 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst654 u2
    have r2 := at_inst654 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+659 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl⟩
  · have dst : s.regs.r12 = record := ptr
    have p0 : s.rip = a.b.entry+773 := act.pc
    let u1 := inst773 s
    have r0 := at_inst773 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+776 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst776 u1
    have r1 := at_inst776 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+779 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst779 u2
    have r2 := at_inst779 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+784 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl⟩
  · have dst : s.regs.r12 = record := ptr
    have p0 : s.rip = a.b.entry+924 := act.pc
    let u1 := inst924 s
    have r0 := at_inst924 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+927 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst927 u1
    have r1 := at_inst927 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+930 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst930 u2
    have r2 := at_inst930 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+935 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.stream,
        congrArg (fun v : Address => v + 16) dst⟩,
      rfl,rfl,rfl⟩

end Quic.StreamTell.X86_64
