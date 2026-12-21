import Proofs.QuicConnTellX86ConnExecute
import Proofs.QuicConnTellX86ConnectSites
import Proofs.QuicConnTellX86ClosingSites
import Proofs.QuicConnTellX86Allocate
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

variable {closing : Bool} {record : Address}

def handleStart (j : Bool) := callOffset (handleCall j) - 10

def handleSetupLog (b : Buffers) (j : Bool) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (handleStart j),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+3),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+6),4,[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : Bool) :
    Scoped os.profile a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (handleStart j)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+3)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+6)) (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  exact .empty

structure HandleArgs (a : Invocation os) (closing : Bool) (record : Address) (s : Cpu) : Prop where
  active : Active a s (callOffset (handleCall closing))
  arena : s.regs.rdi = a.b.arena
  slot : s.regs.rsi = a.b.connection
  output : s.regs.rdx = (record+16)

theorem setupHandle (e : Loaded l a) (act : Active a s (handleStart closing))
    (ptr : s.regs.rbp = record) :
    ∃ t, Path engine os.profile a.b (handleSetupLog a.b closing) s t ∧
      HandleArgs a closing record t ∧ t.mem = s.mem ∧
      t.regs.rbp = record := by
  cases closing
  · let u0 := s
    have p0 : u0.rip = a.b.entry+159 := act.pc
    have r0 := at_inst159 (s := u0) e act.frame act.live p0
    let u1 := inst159 u0
    change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+162 := by
      change u0.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst162 (s := u1) e act.frame act.live p1
    let u2 := inst162 u1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+165 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst165 (s := u2) e act.frame act.live p2
    let u3 := inst165 u2
    change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+169 := by
      change u2.rip+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.connection,
        congrArg (fun v : Address => v+16) ptr⟩,rfl,ptr⟩
  · let u0 := s
    have p0 : u0.rip = a.b.entry+625 := act.pc
    have r0 := at_inst625 (s := u0) e act.frame act.live p0
    let u1 := inst625 u0
    change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+628 := by
      change u0.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst628 (s := u1) e act.frame act.live p1
    let u2 := inst628 u1
    change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+631 := by
      change u1.rip+3 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst631 (s := u2) e act.frame act.live p2
    let u3 := inst631 u2
    change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+635 := by
      change u2.rip+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,act.arena,act.connection,
        congrArg (fun v : Address => v+16) ptr⟩,rfl,ptr⟩

end Quic.ConnTell.X86_64
