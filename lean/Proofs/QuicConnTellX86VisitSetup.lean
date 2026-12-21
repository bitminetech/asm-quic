import Proofs.QuicConnTellX86VisitWrite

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

def visitSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+376,3,[]⟩,
   ⟨b.entry+379,5,[]⟩,
   ⟨b.entry+384,3,[]⟩,
   ⟨b.entry+387,5,[]⟩]

theorem visitSetupScope (e : Loaded l a) : Scoped os.profile a.b (visitSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 379)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 387)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {v : Address}

structure VisitArgs (a : Invocation os) (s : Cpu) : Prop where
  active : Active a s 392
  arena : s.regs.rdi = a.b.arena
  request : s.regs.rsi = (scratchAt os.profile a.b 16)
  actions : s.regs.rdx = a.b.actions
  freed : s.regs.rcx = (scratchAt os.profile a.b 40)

theorem setupVisit (e : Loaded l a) (act : Active a s 376)
    (ptr : s.regs.rbp = v) :
    ∃ t, Path engine os.profile a.b (visitSetupLog a.b) s t ∧
      VisitArgs a t ∧ t.regs.rbp = v ∧ bytes t.mem = bytes s.mem := by
  let u0 := s
  have p0 : u0.rip = a.b.entry+376 := act.pc
  have addr : s.regs.rsp+48 = scratchAt os.profile a.b 16 := by
    rw [act.sp];cases os <;> rfl
  have dst : s.regs.rsp+72 = scratchAt os.profile a.b 40 := by
    rw [act.sp];cases os <;> rfl
  have r0 := at_inst376 (s := u0) e act.frame act.live p0
  let u1 := inst376 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+379 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst379 (s := u1) e act.frame act.live p1
  let u2 := inst379 u1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+384 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst384 (s := u2) e act.frame act.live p2
  let u3 := inst384 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+387 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst387 (s := u3) e act.frame act.live p3
  let u4 := inst387 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+392 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨act.frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,
    act.arena,addr,act.actions,dst⟩,ptr,rfl⟩

end Quic.ConnTell.X86_64
