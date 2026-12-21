import Proofs.QuicStreamTellARM64GuardSites
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Arm64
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

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

variable {w v : Address}

def doneMaskLog (b : Buffers) : List Event :=
  [⟨b.entry+960,4,[]⟩,
   ⟨b.entry+964,4,[]⟩,
   ⟨b.entry+968,4,[]⟩]

theorem doneMaskScope (e : Loaded l a) : Scoped os.profile a.b (doneMaskLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 960)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 964)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 968)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem doneMask (e : Loaded l a) (act : Active a s 960)
    (flag : reg s 9 = w) :
    ∃ t, Path engine os.profile a.b (doneMaskLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 1544) = 0 then 972 else 1064) ∧ reg t 9 = w := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+960 := act.pc
  have r0 := at_inst960 (s := u0) e act.frame act.live p0
  let u1 := inst960 u0
  change Path engine os.profile a.b [⟨a.b.entry+960,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+964 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst964 (s := u1) e act.frame act.live p1
  let u2 := inst964 u1
  change Path engine os.profile a.b [⟨a.b.entry+964,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+968 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst968 (s := u2) e act.frame act.live p2
  have test : ConditionHolds .NE u2.pstate = (! decide ((w &&& 1544) = 0)) := by
    have value : reg u1 9 = w := flag
    change (! (reg u1 9 &&& reg u1 10 == 0)) = _
    rw [value,show reg u1 10 = 1544 from rfl]
    bv_decide
  rw [inst968,test] at r2
  by_cases h : (w &&& 1544) = 0
  · rw [if_pos h]
    rw [if_neg (by rw [decide_eq_true h] <;> decide)] at r2
    let u3 := {u2 with pc := u2.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+968,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+972 := by change u2.pc+4 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,flag⟩
  · rw [if_neg h]
    rw [if_pos (by rw [decide_eq_false h] <;> decide)] at r2
    let u3 := {u2 with pc := u2.pc+96}
    change Path engine os.profile a.b [⟨a.b.entry+968,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+1064 := by change u2.pc+96 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,flag⟩

end Quic.StreamTell.ARM64
