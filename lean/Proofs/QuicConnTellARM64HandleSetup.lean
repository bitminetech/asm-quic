import Proofs.QuicConnTellARM64ConnExecute
import Proofs.QuicConnTellARM64ConnectSites
import Proofs.QuicConnTellARM64ClosingSites
import Proofs.QuicConnTellARM64Allocate
import Proofs.QuicConnTellListWrite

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

variable {closing : Bool} {record : Address}

def handleStart (j : Bool) := callOffset (handleCall j) - 12

def handleSetupLog (b : Buffers) (j : Bool) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (handleStart j),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+4),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (handleStart j+8),4,[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : Bool) :
    Scoped os.profile a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (handleStart j)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+4)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+8)) (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

structure HandleArgs (a : Invocation os) (closing : Bool) (record : Address) (s : Arm64.State) : Prop where
  active : Active a s (callOffset (handleCall closing))
  arena : reg s 0 = a.b.arena
  slot : reg s 1 = a.b.connection
  output : reg s 2 = (record+16)

theorem setupHandle (e : Loaded l a) (act : Active a s (handleStart closing))
    (ptr : reg s 20 = record) :
    ∃ t, Path engine os.profile a.b (handleSetupLog a.b closing) s t ∧
      HandleArgs a closing record t ∧ t.mem = s.mem ∧
      reg t 20 = record := by
  cases closing
  · let u0 := s
    have p0 : u0.pc = a.b.entry+156 := act.pc
    have r0 := at_inst156 (s := u0) e act.frame act.live p0
    let u1 := inst156 u0
    change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+160 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst160 (s := u1) e act.frame act.live p1
    let u2 := inst160 u1
    change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+164 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst164 (s := u2) e act.frame act.live p2
    let u3 := inst164 u2
    change Path engine os.profile a.b [⟨a.b.entry+164,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+168 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.arena,act.connection,
        congrArg (fun v : Address => v+16) ptr⟩,rfl,ptr⟩
  · let u0 := s
    have p0 : u0.pc = a.b.entry+584 := act.pc
    have r0 := at_inst584 (s := u0) e act.frame act.live p0
    let u1 := inst584 u0
    change Path engine os.profile a.b [⟨a.b.entry+584,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+588 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst588 (s := u1) e act.frame act.live p1
    let u2 := inst588 u1
    change Path engine os.profile a.b [⟨a.b.entry+588,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+592 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst592 (s := u2) e act.frame act.live p2
    let u3 := inst592 u2
    change Path engine os.profile a.b [⟨a.b.entry+592,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+596 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),
      ⟨⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,act.arena,act.connection,
        congrArg (fun v : Address => v+16) ptr⟩,rfl,ptr⟩

end Quic.ConnTell.ARM64
