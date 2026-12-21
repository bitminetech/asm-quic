import Proofs.QuicStreamTellPeerReady
import Proofs.QuicStreamTellX86PeerSites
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

def peerMarkLog (b : Buffers) : List Event :=
  [⟨b.entry+1089,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]

theorem peerMarkScope (e : Loaded l a) : Scoped os.profile a.b (peerMarkLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1089)
    (by rw [size os];decide) (by decide) ?_) .empty
  have field := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  intro op h
  rcases List.mem_cons.mp h with rfl|h
  · exact (show reads os.profile a.b (a.b.connection+72) 8 from .inl field)
  · cases List.mem_singleton.mp h;exact (show writes os.profile a.b (a.b.connection+72) 8 from .inl field)

theorem peerMark (e : Loaded l a) (act : Active a s 1089)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine os.profile a.b (peerMarkLog a.b) s t ∧
      Active a t 1097 ∧
      Installed os.profile a.b (written m (a.b.connection+72) ((state.credit.connection.flags ||| 256))) (bytes t.mem) (staged a) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have src := (bank.connField g (d := 72) (by decide)).trans view.connFlags
  have p0 : u0.rip = a.b.entry+1089 := act.pc
  have conn : s.regs.rbx = a.b.connection := act.connection
  have value : s.mem.readSize .q (s.regs.rbx+72) = state.credit.connection.flags := by
    rw [conn,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact src
  have r0 := at_inst1089 (s := u0) e act.frame act.live p0
  let u1 := inst1089 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,conn] at r0
  have p1 : u1.rip = a.b.entry+1097 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u1) (w := (state.credit.connection.flags ||| 256))
    (.inl hit) (by rw [← conn, ← value];rfl)
  exact ⟨u1,r0,⟨frame,p1,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,bank.writeState g hit store⟩

end Quic.StreamTell.X86_64
