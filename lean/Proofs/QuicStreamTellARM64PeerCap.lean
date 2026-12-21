import Proofs.QuicStreamTellARM64PeerBump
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

theorem peerAtMost (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h : ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 =
      (ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 ||
       ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  rw [h,unsignedBelow,cursorEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
  omega

def peerCapLog (b : Buffers) : List Event :=
  [⟨b.entry+988,4,[(.read,b.arena+136,8)]⟩,
   ⟨b.entry+992,4,[]⟩,
   ⟨b.entry+996,4,[]⟩,
   ⟨b.entry+1000,4,[]⟩,
   ⟨b.entry+1004,4,[]⟩]

theorem peerCapScope (e : Loaded l a) : Scoped os.profile a.b (peerCapLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+136,8)) (show reads os.profile a.b (a.b.arena+136) 8 from .inl (g.metadata (d := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 992)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1000)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1004)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerCap (e : Loaded l a) (act : Active a s 988)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (limit : read64At (localBytes a.b m) 136 = BitVec.ofNat 64 q.maxStreams)
    (count : reg s 9 = BitVec.ofNat 64 (state.peerDone+1))
    (small : q.maxStreams ≤ 2^60) (old : state.peerDone ≤ 2^60) :
    ∃ t, Path engine os.profile a.b (peerCapLog a.b) s t ∧
      Active a t 1008 ∧ Installed os.profile a.b m (bytes t.mem) (staged a) ∧
      reg t 10 = BitVec.ofNat 64 (peerLimit q state) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+988 := act.pc
  have arena : reg s 27 = a.b.arena := act.arena
  have hit := g.metadata (d := 136) (by decide)
  have cfg : s.mem.read64 (reg s 27+136) = BitVec.ofNat 64 q.maxStreams := by
    rw [arena,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.arena+136).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact (bank.metadata g (d := 136) (by decide)).trans limit
  have r0 := at_inst988 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [arena];exact .inl hit))
  let u1 := inst988 u0
  change Path engine os.profile a.b [⟨a.b.entry+988,4,[(.read,reg s 27+136,8)]⟩] u0 u1 at r0
  rw [arena] at r0
  have p1 : u1.pc = a.b.entry+992 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst992 (s := u1) e act.frame act.live p1
  let u2 := inst992 u1
  change Path engine os.profile a.b [⟨a.b.entry+992,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+996 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst996 (s := u2) e act.frame act.live p2
  let u3 := inst996 u2
  change Path engine os.profile a.b [⟨a.b.entry+996,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+1000 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1000 (s := u3) e act.frame act.live p3
  let u4 := inst1000 u3
  change Path engine os.profile a.b [⟨a.b.entry+1000,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+1004 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1004 (s := u4) e act.frame act.live p4
  let u5 := inst1004 u4
  change Path engine os.profile a.b [⟨a.b.entry+1004,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+1008 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have total : reg u3 10 = BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1)) := by
    change s.mem.read64 (reg s 27+136) + reg s 9 = _
    rw [cfg,count,peerSum]
  have cap : reg u3 11 = 1152921504606846976 := rfl
  have test : ConditionHolds .LS u4.pstate = decide (q.maxStreams+(state.peerDone+1) ≤ 2^60) := by
    change ConditionHolds .LS (AddWithCarry64 (reg u3 10) (~~~(reg u3 11)) true).2 = _
    rw [peerAtMost,total,cap]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,compareCap small old])
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank,?_⟩
  change (if ConditionHolds .LS u4.pstate then reg u3 10 else reg u3 11) = _
  rw [test,total,cap,peerLimit]
  by_cases h : q.maxStreams+(state.peerDone+1) ≤ 2^60
  · rw [decide_eq_true h,Nat.min_eq_right h];rfl
  · rw [decide_eq_false h,Nat.min_eq_left (by omega)];rfl

end Quic.StreamTell.ARM64
