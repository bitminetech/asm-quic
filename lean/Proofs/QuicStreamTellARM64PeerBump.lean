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

def peerBumpLog (b : Buffers) : List Event :=
  [⟨b.entry+976,4,[(.read,b.connection+2176,8)]⟩,
   ⟨b.entry+980,4,[]⟩,
   ⟨b.entry+984,4,[(.write,b.connection+2176,8)]⟩]

theorem peerBumpScope (e : Loaded l a) : Scoped os.profile a.b (peerBumpLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2176,8)) (show reads os.profile a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 980)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 984)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2176,8)) (show writes os.profile a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  exact .empty

theorem peerBump (e : Loaded l a) (act : Active a s 976)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine os.profile a.b (peerBumpLog a.b) s t ∧
      Active a t 988 ∧
      Installed os.profile a.b (written m (a.b.connection+2176) (BitVec.ofNat 64 (state.peerDone+1))) (bytes t.mem) (staged a) ∧
      reg t 9 = BitVec.ofNat 64 (state.peerDone+1) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2176) (n := 8) (by decide) (by decide)
  have src := (bank.connField g (d := 2176) (by decide)).trans view.peerDone
  have p0 : u0.pc = a.b.entry+976 := act.pc
  have conn : reg s 19 = a.b.connection := act.connection
  have value : s.mem.read64 (reg s 19+2176) = BitVec.ofNat 64 state.peerDone := by
    rw [conn,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.connection+2176).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact src
  have r0 := at_inst976 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [conn];exact .inl hit))
  let u1 := inst976 u0
  change Path engine os.profile a.b [⟨a.b.entry+976,4,[(.read,reg s 19+2176,8)]⟩] u0 u1 at r0
  rw [conn] at r0
  have p1 : u1.pc = a.b.entry+980 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst980 (s := u1) e act.frame act.live p1
  let u2 := inst980 u1
  change Path engine os.profile a.b [⟨a.b.entry+980,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+984 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst984 (s := u2) e act.frame act.live p2 (act.frame.write e _ _ (by change writes os.profile a.b (reg s 19+2176) 8;rw [conn];exact .inl hit))
  let u3 := inst984 u2
  change Path engine os.profile a.b [⟨a.b.entry+984,4,[(.write,reg s 19+2176,8)]⟩] u2 u3 at r2
  rw [conn] at r2
  have p3 : u3.pc = a.b.entry+988 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have inc : reg u3 9 = BitVec.ofNat 64 (state.peerDone+1) := by
    change s.mem.read64 (reg s 19+2176) + 1 = _
    rw [value,BitVec.ofNat_add];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u3) (w := BitVec.ofNat 64 (state.peerDone+1))
    (.inl hit) (by rw [← conn, ← inc];rfl)
  exact ⟨u3,r0.append (r1.append (r2)),⟨frame,p3,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank.writeState g hit store,inc⟩

end Quic.StreamTell.ARM64
