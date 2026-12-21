import Proofs.QuicConnTellARM64VisitWrite

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

def visitSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+356,4,[]⟩,
   ⟨b.entry+360,4,[]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩]

theorem visitSetupScope (e : Loaded l a) : Scoped os.profile a.b (visitSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {v : Address}

structure VisitArgs (a : Invocation os) (s : Arm64.State) : Prop where
  active : Active a s 372
  arena : reg s 0 = a.b.arena
  request : reg s 1 = (scratchAt os.profile a.b 16)
  actions : reg s 2 = a.b.actions
  freed : reg s 3 = (scratchAt os.profile a.b 40)

theorem setupVisit (e : Loaded l a) (act : Active a s 356)
    (ptr : reg s 20 = v) :
    ∃ t, Path engine os.profile a.b (visitSetupLog a.b) s t ∧
      VisitArgs a t ∧ reg t 20 = v ∧ bytes t.mem = bytes s.mem := by
  let u0 := s
  have p0 : u0.pc = a.b.entry+356 := act.pc
  have addr : s.sp+112 = scratchAt os.profile a.b 16 := by
    rw [act.sp];cases os <;> rfl
  have dst : s.sp+136 = scratchAt os.profile a.b 40 := by
    rw [act.sp];cases os <;> rfl
  have r0 := at_inst356 (s := u0) e act.frame act.live p0
  let u1 := inst356 u0
  change Path engine os.profile a.b [⟨a.b.entry+356,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+360 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst360 (s := u1) e act.frame act.live p1
  let u2 := inst360 u1
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+364 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst364 (s := u2) e act.frame act.live p2
  let u3 := inst364 u2
  change Path engine os.profile a.b [⟨a.b.entry+364,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+368 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst368 (s := u3) e act.frame act.live p3
  let u4 := inst368 u3
  change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+372 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨act.frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,
    act.arena,addr,act.actions,dst⟩,ptr,rfl⟩

end Quic.ConnTell.ARM64
