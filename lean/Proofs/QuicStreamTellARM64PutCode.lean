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

def putCodeLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+772,4,[(.read,b.stream+56,8)]⟩,
   ⟨b.entry+776,4,[(.write,record+24,8)]⟩]

theorem putCodeScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped os.profile a.b (putCodeLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+56,8)) (show reads os.profile a.b (a.b.stream+56) 8 from .inl (g.streamRead (d := 56) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl dst)))) ?_
  exact .empty

theorem putCode (e : Loaded l a) (act : Active a s 772)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8)
    (src0 : wordAt m (a.b.stream+56) = w) :
    ∃ t, Path engine os.profile a.b (putCodeLog a.b record) s t ∧
      Active a t 780 ∧ Installed os.profile a.b (written m (record+24) w) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd56 := g.streamRead (d := 56) (n := 8) (by decide) (by decide)
  have orig56 := (sameWord g.state rd56 (bank.state g)).trans src0
  have p0 : u0.pc = a.b.entry+772 := act.pc
  have stream : reg s 20 = a.b.stream := act.stream
  have recordEq : reg s 21 = record := ptr
  have val56 : s.mem.read64 (reg s 20+56) = w := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+56).toNat+8 ≤ 2^64 from subvalid g.state rd56)]
    exact orig56
  have perm0 : u0.mem.canRead (reg s 20+56) 8 = true := act.frame.read e _ _ (by rw [stream];exact (.inl rd56))
  have r0 := at_inst772 (s := u0) e act.frame act.live p0 perm0
  let u1 := inst772 u0
  change Path engine os.profile a.b [⟨a.b.entry+772,4,[(.read,reg s 20+56,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+776 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have perm1 : u1.mem.canWrite (reg s 21+24) 8 = true := act.frame.write e _ _ (by rw [recordEq];exact (.inr (.inl dst)))
  have r1 := at_inst776 (s := u1) e act.frame act.live p1 perm1
  let u2 := inst776 u1
  change Path engine os.profile a.b [⟨a.b.entry+776,4,[(.write,reg s 21+24,8)]⟩] u1 u2 at r1
  rw [recordEq] at r1
  have p2 : u2.pc = a.b.entry+780 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame1,store1⟩ := store_at e act.frame (t := u2) (w := w)
    (.inr (.inl dst)) (by rw [← recordEq, ← val56];rfl)
  have bank1 := bank.writeList g dst store1
  exact ⟨u2,r0.append (r1),
    ⟨frame1,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank1⟩

end Quic.StreamTell.ARM64
