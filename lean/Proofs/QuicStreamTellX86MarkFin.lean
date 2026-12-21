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

def markFinLog (b : Buffers) : List Event :=
  [⟨b.entry+664,8,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]

theorem markFinScope (e : Loaded l a) : Scoped os.profile a.b (markFinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) ?_) .empty
  have field := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  intro op h
  rcases List.mem_cons.mp h with rfl|h
  · exact (show reads os.profile a.b (a.b.stream+48) 8 from .inl field)
  · cases List.mem_singleton.mp h;exact (show writes os.profile a.b (a.b.stream+48) 8 from .inl field)

theorem markFin (e : Loaded l a) (act : Active a s 664)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (src0 : wordAt m (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (markFinLog a.b) s t ∧
      Active a t 672 ∧ Installed os.profile a.b (written m (a.b.stream+48) (w ||| 8448)) (bytes t.mem) slots := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have orig48 := (sameWord g.state rd48 (bank.state g)).trans src0
  have p0 : u0.rip = a.b.entry+664 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have val48 : s.mem.readSize .q (s.regs.rbp+48) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact orig48
  have r0 := at_inst664 (s := u0) e act.frame act.live p0
  let u1 := inst664 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+672 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame0,store0⟩ := store_at e act.frame (t := u1) (w := (w ||| 8448))
    (.inl rd48) (by rw [← stream, ← val48];rfl)
  have bank0 := bank.writeState g rd48 store0
  exact ⟨u1,r0,
    ⟨frame0,p1,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank0⟩

end Quic.StreamTell.X86_64
