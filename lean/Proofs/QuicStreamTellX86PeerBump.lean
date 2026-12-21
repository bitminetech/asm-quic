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

def peerBumpLog (b : Buffers) : List Event :=
  [⟨b.entry+1029,7,[(.read,b.connection+2176,8)]⟩,
   ⟨b.entry+1036,3,[]⟩,
   ⟨b.entry+1039,7,[(.write,b.connection+2176,8)]⟩]

theorem peerBumpScope (e : Loaded l a) : Scoped os.profile a.b (peerBumpLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1029)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2176,8)) (show reads os.profile a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1036)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1039)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2176,8)) (show writes os.profile a.b (a.b.connection+2176) 8 from .inl (g.connRead (d := 2176) (by decide) (by decide))))) ?_
  exact .empty

theorem peerBump (e : Loaded l a) (act : Active a s 1029)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine os.profile a.b (peerBumpLog a.b) s t ∧
      Active a t 1046 ∧
      Installed os.profile a.b (written m (a.b.connection+2176) (BitVec.ofNat 64 (state.peerDone+1))) (bytes t.mem) (staged a) ∧
      t.regs.rax = BitVec.ofNat 64 (state.peerDone+1) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2176) (n := 8) (by decide) (by decide)
  have src := (bank.connField g (d := 2176) (by decide)).trans view.peerDone
  have p0 : u0.rip = a.b.entry+1029 := act.pc
  have conn : s.regs.rbx = a.b.connection := act.connection
  have value : s.mem.readSize .q (s.regs.rbx+2176) = BitVec.ofNat 64 state.peerDone := by
    rw [conn,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.connection+2176).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact src
  have r0 := at_inst1029 (s := u0) e act.frame act.live p0
  let u1 := inst1029 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,s.regs.rbx+2176,8)]⟩] u0 u1 at r0
  rw [p0,conn] at r0
  have p1 : u1.rip = a.b.entry+1036 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1036 (s := u1) e act.frame act.live p1
  let u2 := inst1036 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1039 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1039 (s := u2) e act.frame act.live p2
  let u3 := inst1039 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,7,[(.write,s.regs.rbx+2176,8)]⟩] u2 u3 at r2
  rw [p2,conn] at r2
  have p3 : u3.rip = a.b.entry+1046 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have inc : u3.regs.rax = BitVec.ofNat 64 (state.peerDone+1) := by
    change s.mem.readSize .q (s.regs.rbx+2176) + 1 = _
    rw [value,BitVec.ofNat_add];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u3) (w := BitVec.ofNat 64 (state.peerDone+1))
    (.inl hit) (by rw [← conn, ← inc];rfl)
  exact ⟨u3,r0.append (r1.append (r2)),⟨frame,p3,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,bank.writeState g hit store,inc⟩

end Quic.StreamTell.X86_64
