import Proofs.QuicStreamTellARM64LateEndSites
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)
variable {record w v : Address}

def markFinLog (b : Buffers) : List Event :=
  [⟨b.entry+652,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+656,4,[]⟩,
   ⟨b.entry+660,4,[]⟩,
   ⟨b.entry+664,4,[(.write,b.stream+48,8)]⟩]

theorem markFinScope (e : Loaded l a) : Scoped os.profile a.b (markFinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 652)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+48,8)) (show writes os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  exact .empty

theorem markFin (e : Loaded l a) (act : Active a s 652)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (src0 : wordAt m (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (markFinLog a.b) s t ∧
      Active a t 668 ∧ Installed os.profile a.b (written m (a.b.stream+48) (w ||| 8448)) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have orig48 := (sameWord g.state rd48 (bank.state g)).trans src0
  have p0 : u0.pc = a.b.entry+652 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have val48 : s.mem.read64 (reg s 20+48) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact orig48
  have perm0 : u0.mem.canRead (reg s 20+48) 8 = true := act.frame.read e _ _ (by rw [stream];exact (.inl rd48))
  have r0 := at_inst652 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst652 u0
  change Path engine os.profile a.b [⟨a.b.entry+652,4,[(.read,reg s 20+48,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+656 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst656 (s := u1) e act.frame act.live p1
  let u2 := inst656 u1
  change Path engine os.profile a.b [⟨a.b.entry+656,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+660 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst660 (s := u2) e act.frame act.live p2
  let u3 := inst660 u2
  change Path engine os.profile a.b [⟨a.b.entry+660,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+664 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have perm3 : u3.mem.canWrite (reg s 20+48) 8 = true := act.frame.write e _ _ (by rw [stream];exact (.inl rd48))
  have r3 := at_inst664 (s := u3) e act.frame act.live p3 perm3
  let u4 := inst664 u3
  change Path engine os.profile a.b [⟨a.b.entry+664,4,[(.write,reg s 20+48,8)]⟩] u3 u4 at r3
  rw [stream] at r3
  have p4 : u4.pc = a.b.entry+668 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame3,store3⟩ := store_at e act.frame (t := u4) (w := (w ||| 8448))
    (.inl rd48) (by rw [← stream, ← val48];rfl)
  have bank3 := bank.writeState g rd48 store3
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨frame3,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank3⟩

end Quic.StreamTell.ARM64
