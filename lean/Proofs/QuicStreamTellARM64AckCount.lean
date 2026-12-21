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

def ackCountLog (b : Buffers) : List Event :=
  [⟨b.entry+796,4,[(.read,b.stream+112,8)]⟩,
   ⟨b.entry+800,4,[(.read,b.stream+344,8)]⟩,
   ⟨b.entry+804,4,[]⟩,
   ⟨b.entry+808,4,[]⟩]

theorem ackCountScope (e : Loaded l a) : Scoped os.profile a.b (ackCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 796)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads os.profile a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 800)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 808)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackCount (e : Loaded l a) (act : Active a s 796)
    (src0 : wordAt (bytes s.mem) (a.b.stream+112) = w)
    (src1 : wordAt (bytes s.mem) (a.b.stream+344) = v) :
    ∃ t, Path engine os.profile a.b (ackCountLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if w = v then 924 else 812) := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have p0 : u0.pc = a.b.entry+796 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have val0 : s.mem.read64 (reg s 20+112) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+112).toNat+8 ≤ 2^64 from subvalid g.state rd112)]
    exact src0
  have perm0 : s.mem.canRead (reg s 20+112) 8 = true := act.frame.read e _ _ (by rw [stream];exact .inl rd112)
  have val1 : s.mem.read64 (reg s 20+344) = v := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+344).toNat+8 ≤ 2^64 from subvalid g.state rd344)]
    exact src1
  have perm1 : s.mem.canRead (reg s 20+344) 8 = true := act.frame.read e _ _ (by rw [stream];exact .inl rd344)
  have r0 := at_inst796 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst796 u0
  change Path engine os.profile a.b [⟨a.b.entry+796,4,[(.read,reg s 20+112,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+800 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst800 (s := u1) e act.frame act.live p1 perm1
  let u2 := inst800 u1
  change Path engine os.profile a.b [⟨a.b.entry+800,4,[(.read,reg s 20+344,8)]⟩] u1 u2 at r1
  rw [stream] at r1
  have p2 : u2.pc = a.b.entry+804 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst804 (s := u2) e act.frame act.live p2
  let u3 := inst804 u2
  change Path engine os.profile a.b [⟨a.b.entry+804,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+808 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst808 (s := u3) e act.frame act.live p3
  have test : ConditionHolds .EQ u3.pstate = decide (w = v) := by
    have lhs : reg u2 9 = w := val0
    have rhs : reg u2 10 = v := val1
    change ConditionHolds .EQ (AddWithCarry64 (reg u2 9) (~~~(reg u2 10)) true).2 = _
    rw [cursorEq,lhs,rhs]
  rw [inst808,test] at r3
  by_cases h : w = v
  · rw [if_pos h]
    rw [if_pos (by rw [decide_eq_true h] <;> decide)] at r3
    let u4 := {u3 with pc := u3.pc+116}
    change Path engine os.profile a.b [⟨a.b.entry+808,4,[]⟩] u3 u4 at r3
    have last : u4.pc = a.b.entry+924 := by change u3.pc+116 = _;rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩⟩
  · rw [if_neg h]
    rw [if_neg (by rw [decide_eq_false h] <;> decide)] at r3
    let u4 := {u3 with pc := u3.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+808,4,[]⟩] u3 u4 at r3
    have last : u4.pc = a.b.entry+812 := by change u3.pc+4 = _;rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩⟩

end Quic.StreamTell.ARM64
