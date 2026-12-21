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

def finFlagsLog (b : Buffers) : List Event :=
  [⟨b.entry+528,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+532,4,[]⟩]

theorem finFlagsScope (e : Loaded l a) : Scoped os.profile a.b (finFlagsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem finFlags (e : Loaded l a) (act : Active a s 528)
    (src0 : wordAt (bytes s.mem) (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (finFlagsLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 256) = 0 then 536 else 668) ∧ reg t 9 = w := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have p0 : u0.pc = a.b.entry+528 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have val0 : s.mem.read64 (reg s 20+48) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact src0
  have perm0 : s.mem.canRead (reg s 20+48) 8 = true := act.frame.read e _ _ (by rw [stream];exact .inl rd48)
  have r0 := at_inst528 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst528 u0
  change Path engine os.profile a.b [⟨a.b.entry+528,4,[(.read,reg s 20+48,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+532 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst532 (s := u1) e act.frame act.live p1
  have test : (reg u1 9).getLsbD 8 = (! decide ((w &&& 256) = 0)) := by
    have value : reg u1 9 = w := val0
    rw [value]
    exact (show ∀ z : Address, z.getLsbD 8 = (! decide (z &&& 256 = 0)) by intro z;bv_decide) w
  rw [inst532,test] at r1
  by_cases h : (w &&& 256) = 0
  · rw [if_pos h]
    rw [if_neg (by rw [decide_eq_true h] <;> decide)] at r1
    let u2 := {u1 with pc := u1.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+532,4,[]⟩] u1 u2 at r1
    have last : u2.pc = a.b.entry+536 := by change u1.pc+4 = _;rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,val0⟩
  · rw [if_neg h]
    rw [if_pos (by rw [decide_eq_false h] <;> decide)] at r1
    let u2 := {u1 with pc := u1.pc+136}
    change Path engine os.profile a.b [⟨a.b.entry+532,4,[]⟩] u1 u2 at r1
    have last : u2.pc = a.b.entry+668 := by change u1.pc+136 = _;rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,val0⟩

end Quic.StreamTell.ARM64
