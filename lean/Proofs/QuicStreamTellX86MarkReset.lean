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

def markResetLog (b : Buffers) : List Event :=
  [⟨b.entry+798,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+802,4,[]⟩,
   ⟨b.entry+806,6,[]⟩,
   ⟨b.entry+812,4,[(.write,b.stream+48,8)]⟩]

theorem markResetScope (e : Loaded l a) : Scoped os.profile a.b (markResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 798)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 802)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 806)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 812)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+48,8)) (show writes os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  exact .empty

theorem markReset (e : Loaded l a) (act : Active a s 798)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (src0 : wordAt m (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (markResetLog a.b) s t ∧
      Active a t 816 ∧ Installed os.profile a.b (written m (a.b.stream+48) ((w &&& ~~~8) ||| 16384)) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have orig48 := (sameWord g.state rd48 (bank.state g)).trans src0
  have p0 : u0.rip = a.b.entry+798 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have val48 : s.mem.readSize .q (s.regs.rbp+48) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact orig48
  have r0 := at_inst798 (s := u0) e act.frame act.live p0
  let u1 := inst798 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbp+48,8)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+802 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst802 (s := u1) e act.frame act.live p1
  let u2 := inst802 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+806 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst806 (s := u2) e act.frame act.live p2
  let u3 := inst806 u2
  change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+812 := by
    change u2.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst812 (s := u3) e act.frame act.live p3
  let u4 := inst812 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.write,s.regs.rbp+48,8)]⟩] u3 u4 at r3
  rw [p3,stream] at r3
  have p4 : u4.rip = a.b.entry+816 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame3,store3⟩ := store_at e act.frame (t := u4) (w := ((w &&& ~~~8) ||| 16384))
    (.inl rd48) (by rw [← stream, ← val48];rfl)
  have bank3 := bank.writeState g rd48 store3
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨frame3,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank3⟩

end Quic.StreamTell.X86_64
