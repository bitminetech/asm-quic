import Proofs.QuicStreamTellARM64Slide
import Proofs.QuicStreamTellTrim

namespace Quic.StreamTell.ARM64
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

def pointersLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+496,4,[]⟩,
   ⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[]⟩]

theorem pointersScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (pointersLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pointers (e : Loaded l a) (act : Active a s 496)
    (bank : Installed os.profile a.b (trimmed a.b m x n) (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x) :
    ∃ t, Path engine os.profile a.b (pointersLog a.b x) s t ∧
      Active a t 508 ∧
      Installed os.profile a.b (trimmed a.b m x n) (bytes t.mem) slots ∧
      reg t 1 = (compact a.b x n).src ∧ reg t 0 = (compact a.b x n).dst ∧
      reg t 2 = BitVec.ofNat 64 (x.data.length-n) := by
  have g := e.geometry
  let u0 := s
  have p0 : s.pc = a.b.entry+496 := act.pc
  have ptr : reg s 22 = blockPtr a.b x := base
  have size : reg s 24 = BitVec.ofNat 64 n := amount
  have length : reg s 10 = BitVec.ofNat 64 (x.data.length-n) := len
  have r0 := at_inst496 (s := u0) e act.frame act.live p0
  let u1 := inst496 u0
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+500 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst500 (s := u1) e act.frame act.live p1
  let u2 := inst500 u1
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+504 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst504 (s := u2) e act.frame act.live p2
  let u3 := inst504 u2
  change Path engine os.profile a.b [⟨a.b.entry+504,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+508 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),
    ⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    bank,?_,?_,length⟩
  · change reg s 22+24+reg s 24 = _
    rw [ptr,size];rfl
  · change reg s 22+24 = _
    rw [ptr];rfl

end Quic.StreamTell.ARM64
