import Proofs.QuicStreamTellARM64PeerCap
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

open Arm64
def peerCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+1008,4,[(.read,b.connection+2168,8)]⟩,
   ⟨b.entry+1012,4,[]⟩,
   ⟨b.entry+1016,4,[]⟩]

theorem peerCheckScope (e : Loaded l a) : Scoped os.profile a.b (peerCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1008)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2168,8)) (show reads os.profile a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1012)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1016)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerCheck (e : Loaded l a) (act : Active a s 1008)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (src : read64At (localBytes a.b m) (a.b.layout.conn+2168) = BitVec.ofNat 64 state.peerMax)
    (max : state.peerMax ≤ 2^60) (value : reg s 10 = BitVec.ofNat 64 (peerLimit q state)) :
    ∃ t, Path engine os.profile a.b (peerCheckLog a.b) s t ∧
      Active a t (if state.peerMax < peerLimit q state then 1020 else releasePC) ∧
      Installed os.profile a.b m (bytes t.mem) (staged a) ∧ reg t 10 = BitVec.ofNat 64 (peerLimit q state) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have old := (bank.connField g (d := 2168) (by decide)).trans src
  have p0 : u0.pc = a.b.entry+1008 := act.pc
  have conn : reg s 19 = a.b.connection := act.connection
  have arg : s.mem.read64 (reg s 19+2168) = BitVec.ofNat 64 state.peerMax := by
    rw [conn,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.connection+2168).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact old
  have r0 := at_inst1008 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [conn];exact .inl hit))
  let u1 := inst1008 u0
  change Path engine os.profile a.b [⟨a.b.entry+1008,4,[(.read,reg s 19+2168,8)]⟩] u0 u1 at r0
  rw [conn] at r0
  have p1 : u1.pc = a.b.entry+1012 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1012 (s := u1) e act.frame act.live p1
  let u2 := inst1012 u1
  change Path engine os.profile a.b [⟨a.b.entry+1012,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+1016 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1016 (s := u2) e act.frame act.live p2
  have test : ConditionHolds .LS u2.pstate = decide (¬state.peerMax < peerLimit q state) := by
    change ConditionHolds .LS (AddWithCarry64 (reg s 10) (~~~(s.mem.read64 (reg s 19+2168))) true).2 = _
    rw [peerAtMost,value,arg]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,comparePeer q max])
  rw [inst1016,test] at r2
  by_cases h : state.peerMax < peerLimit q state
  · rw [if_pos h]
    rw [if_neg (by simp [h])] at r2
    let u3 := {u2 with pc := u2.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+1016,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+1020 := by change u2.pc+4 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank,value⟩
  · rw [if_neg h]
    rw [if_pos (by simp [h])] at r2
    let u3 := {u2 with pc := u2.pc+20}
    change Path engine os.profile a.b [⟨a.b.entry+1016,4,[]⟩] u2 u3 at r2
    have last : u3.pc = a.b.entry+1036 := by change u2.pc+20 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank,value⟩

end Quic.StreamTell.ARM64
