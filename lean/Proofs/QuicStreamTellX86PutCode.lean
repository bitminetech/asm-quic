import Proofs.QuicStreamTellX86LateEndSites
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.StreamFree.Registered (written)
variable {record w v : Address}

def putCodeLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+789,4,[(.read,b.stream+56,8)]⟩,
   ⟨b.entry+793,5,[(.write,record+24,8)]⟩]

theorem putCodeScope (e : Loaded l a) (dst : inside a.b.list (record+24) 8) :
    Scoped os.profile a.b (putCodeLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 789)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+56,8)) (show reads os.profile a.b (a.b.stream+56) 8 from .inl (g.streamRead (d := 56) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 793)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (show writes os.profile a.b (record+24) 8 from .inr (.inl dst)))) ?_
  exact .empty

theorem putCode (e : Loaded l a) (act : Active a s 789)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (ptr : HeadReg s record) (dst : inside a.b.list (record+24) 8)
    (src0 : wordAt m (a.b.stream+56) = w) :
    ∃ t, Path engine os.profile a.b (putCodeLog a.b record) s t ∧
      Active a t 798 ∧ Installed os.profile a.b (written m (record+24) w) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd56 := g.streamRead (d := 56) (n := 8) (by decide) (by decide)
  have orig56 := (sameWord g.state rd56 (bank.state g)).trans src0
  have p0 : u0.rip = a.b.entry+789 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have recordEq : s.regs.r12 = record := ptr
  have val56 : s.mem.readSize .q (s.regs.rbp+56) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+56).toNat+8 ≤ 2^64 from subvalid g.state rd56)]
    exact orig56
  have r0 := at_inst789 (s := u0) e act.frame act.live p0
  let u1 := inst789 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbp+56,8)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+793 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst793 (s := u1) e act.frame act.live p1
  let u2 := inst793 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.r12+24,8)]⟩] u1 u2 at r1
  rw [p1,recordEq] at r1
  have p2 : u2.rip = a.b.entry+798 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame1,store1⟩ := store_at e act.frame (t := u2) (w := w)
    (.inr (.inl dst)) (by rw [← recordEq, ← val56];rfl)
  have bank1 := bank.writeList g dst store1
  exact ⟨u2,r0.append (r1),
    ⟨frame1,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank1⟩

end Quic.StreamTell.X86_64
