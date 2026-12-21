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

def resetFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+668,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+672,4,[]⟩,
   ⟨b.entry+676,4,[]⟩]

theorem resetFlagScope (e : Loaded l a) : Scoped os.profile a.b (resetFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetFlag (e : Loaded l a) (act : Active a s 668)
    (src0 : wordAt (bytes s.mem) (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (resetFlagLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 8) = 0 then 796 else 680) := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have p0 : u0.pc = a.b.entry+668 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have val0 : s.mem.read64 (reg s 20+48) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact src0
  have perm0 : s.mem.canRead (reg s 20+48) 8 = true := act.frame.read e _ _ (by rw [stream];exact .inl rd48)
  have r0 := at_inst668 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst668 u0
  change Path engine os.profile a.b [⟨a.b.entry+668,4,[(.read,reg s 20+48,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+672 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst672 (s := u1) e act.frame act.live p1
  let u2 := inst672 u1
  change Path engine os.profile a.b [⟨a.b.entry+672,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+676 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst676 (s := u2) e act.frame act.live p2
  have test : ConditionHolds .EQ u2.pstate = decide ((w &&& 8) = 0) := by
    have value : reg u1 9 = w := val0
    change (reg u1 9 &&& 8 == 0) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,decide_eq_true_eq]
  rw [inst676,test] at r2
  by_cases h : (w &&& 8) = 0
  · rw [if_pos h]
    rw [if_pos (by rw [decide_eq_true h] <;> decide)] at r2
    let u3 := {u2 with pc := u2.pc+120}
    change Path engine os.profile a.b [⟨a.b.entry+676,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+796 := by change u2.pc+120 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩⟩
  · rw [if_neg h]
    rw [if_neg (by rw [decide_eq_false h] <;> decide)] at r2
    let u3 := {u2 with pc := u2.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+676,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+680 := by change u2.pc+4 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩⟩

end Quic.StreamTell.ARM64
