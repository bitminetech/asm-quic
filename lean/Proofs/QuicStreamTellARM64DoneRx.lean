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

def doneRxLog (b : Buffers) : List Event :=
  [⟨b.entry+948,4,[]⟩]

theorem doneRxScope (e : Loaded l a) : Scoped os.profile a.b (doneRxLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 948)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem doneRx (e : Loaded l a) (act : Active a s 948)
    (flag : reg s 9 = w) :
    ∃ t, Path engine os.profile a.b (doneRxLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 256) = 0 then 1064 else 952) ∧ reg t 9 = w := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+948 := act.pc
  have r0 := at_inst948 (s := u0) e act.frame act.live p0
  have test : (reg u0 9).getLsbD 8 = (! decide ((w &&& 256) = 0)) := by
    have value : reg u0 9 = w := flag
    rw [value]
    exact (show ∀ z : Address, z.getLsbD 8 = (! decide (z &&& 256 = 0)) by intro z;bv_decide) w
  rw [inst948,test] at r0
  by_cases h : (w &&& 256) = 0
  · rw [if_pos h]
    rw [if_neg (by rw [decide_eq_true h] <;> decide)] at r0
    let u1 := {u0 with pc := u0.pc+116}
    change Path engine os.profile a.b [⟨a.b.entry+948,4,[]⟩] u0 u1 at r0
    have last : u1.pc = a.b.entry+1064 := by change u0.pc+116 = _;rw [p0,BitVec.add_assoc];rfl
    exact ⟨u1,r0,rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,flag⟩
  · rw [if_neg h]
    rw [if_pos (by rw [decide_eq_false h] <;> decide)] at r0
    let u1 := {u0 with pc := u0.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+948,4,[]⟩] u0 u1 at r0
    have last : u1.pc = a.b.entry+952 := by change u0.pc+4 = _;rw [p0,BitVec.add_assoc];rfl
    exact ⟨u1,r0,rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,flag⟩

end Quic.StreamTell.ARM64
