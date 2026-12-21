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

def peerStoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1082,7,[(.write,b.connection+2168,8)]⟩]

theorem peerStoreScope (e : Loaded l a) : Scoped os.profile a.b (peerStoreLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1082)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2168,8)) (show writes os.profile a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  exact .empty

theorem peerStore {v : Address} (e : Loaded l a) (act : Active a s 1082)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (value : s.regs.rcx = v) :
    ∃ t, Path engine os.profile a.b (peerStoreLog a.b) s t ∧
      Active a t 1089 ∧
      Installed os.profile a.b (written m (a.b.connection+2168) (v)) (bytes t.mem) (staged a) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have p0 : u0.rip = a.b.entry+1082 := act.pc
  have conn : s.regs.rbx = a.b.connection := act.connection
  have r0 := at_inst1082 (s := u0) e act.frame act.live p0
  let u1 := inst1082 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.write,s.regs.rbx+2168,8)]⟩] u0 u1 at r0
  rw [p0,conn] at r0
  have p1 : u1.rip = a.b.entry+1089 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u1) (w := v)
    (.inl hit) (by rw [← conn, ← value];rfl)
  exact ⟨u1,r0,⟨frame,p1,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,bank.writeState g hit store⟩

end Quic.StreamTell.X86_64
