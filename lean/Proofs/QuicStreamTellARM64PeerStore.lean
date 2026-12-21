import Proofs.QuicStreamTellPeerReady
import Proofs.QuicStreamTellARM64PeerSites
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

def peerStoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1020,4,[(.write,b.connection+2168,8)]⟩]

theorem peerStoreScope (e : Loaded l a) : Scoped os.profile a.b (peerStoreLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1020)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2168,8)) (show writes os.profile a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  exact .empty

theorem peerStore {v : Address} (e : Loaded l a) (act : Active a s 1020)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (value : reg s 10 = v) :
    ∃ t, Path engine os.profile a.b (peerStoreLog a.b) s t ∧
      Active a t 1024 ∧
      Installed os.profile a.b (written m (a.b.connection+2168) (v)) (bytes t.mem) (staged a) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have p0 : u0.pc = a.b.entry+1020 := act.pc
  have conn : reg s 19 = a.b.connection := act.connection
  have r0 := at_inst1020 (s := u0) e act.frame act.live p0 (act.frame.write e _ _ (by rw [conn];exact .inl hit))
  let u1 := inst1020 u0
  change Path engine os.profile a.b [⟨a.b.entry+1020,4,[(.write,reg s 19+2168,8)]⟩] u0 u1 at r0
  rw [conn] at r0
  have p1 : u1.pc = a.b.entry+1024 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u1) (w := v)
    (.inl hit) (by rw [← conn, ← value];rfl)
  exact ⟨u1,r0,⟨frame,p1,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank.writeState g hit store⟩

end Quic.StreamTell.ARM64
