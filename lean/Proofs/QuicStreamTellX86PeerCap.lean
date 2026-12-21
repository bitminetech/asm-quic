import Proofs.QuicStreamTellX86PeerBump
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

theorem peerAtMost (x y : Address) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  have h : Cc.be.eval (Flags.sub .q x y f) =
      (Cc.b.eval (Flags.sub .q x y f) || Cc.e.eval (Flags.sub .q x y f)) := by simp [Cc.eval]
  rw [h,unsignedBelow,cursorEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
  omega

def peerCapLog (b : Buffers) : List Event :=
  [⟨b.entry+1046,7,[(.read,b.arena+136,8)]⟩,
   ⟨b.entry+1053,3,[]⟩,
   ⟨b.entry+1056,10,[]⟩,
   ⟨b.entry+1066,3,[]⟩,
   ⟨b.entry+1069,4,[]⟩]

theorem peerCapScope (e : Loaded l a) : Scoped os.profile a.b (peerCapLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1046)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+136,8)) (show reads os.profile a.b (a.b.arena+136) 8 from .inl (g.metadata (d := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1053)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1056)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1066)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1069)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerCap (e : Loaded l a) (act : Active a s 1046)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (limit : read64At (localBytes a.b m) 136 = BitVec.ofNat 64 q.maxStreams)
    (count : s.regs.rax = BitVec.ofNat 64 (state.peerDone+1))
    (small : q.maxStreams ≤ 2^60) (old : state.peerDone ≤ 2^60) :
    ∃ t, Path engine os.profile a.b (peerCapLog a.b) s t ∧
      Active a t 1073 ∧ Installed os.profile a.b m (bytes t.mem) (staged a) ∧
      t.regs.rcx = BitVec.ofNat 64 (peerLimit q state) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+1046 := act.pc
  have arena : s.regs.r15 = a.b.arena := act.arena
  have hit := g.metadata (d := 136) (by decide)
  have cfg : s.mem.readSize .q (s.regs.r15+136) = BitVec.ofNat 64 q.maxStreams := by
    rw [arena,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.arena+136).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact (bank.metadata g (d := 136) (by decide)).trans limit
  have r0 := at_inst1046 (s := u0) e act.frame act.live p0
  let u1 := inst1046 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,s.regs.r15+136,8)]⟩] u0 u1 at r0
  rw [p0,arena] at r0
  have p1 : u1.rip = a.b.entry+1053 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1053 (s := u1) e act.frame act.live p1
  let u2 := inst1053 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1056 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1056 (s := u2) e act.frame act.live p2
  let u3 := inst1056 u2
  change Path engine os.profile a.b [⟨u2.rip,10,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+1066 := by
    change u2.rip+10 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1066 (s := u3) e act.frame act.live p3
  let u4 := inst1066 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+1069 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1069 (s := u4) e act.frame act.live p4
  let u5 := inst1069 u4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+1073 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have total : u3.regs.rcx = BitVec.ofNat 64 (q.maxStreams+(state.peerDone+1)) := by
    change s.mem.readSize .q (s.regs.r15+136) + s.regs.rax = _
    rw [cfg,count,peerSum]
  have cap : u3.regs.rdx = 1152921504606846976 := rfl
  have test : Cc.be.eval u4.flags = decide (q.maxStreams+(state.peerDone+1) ≤ 2^60) := by
    change Cc.be.eval (Flags.sub .q u3.regs.rcx u3.regs.rdx u3.flags) = _
    rw [peerAtMost,total,cap]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,compareCap small old])
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,bank,?_⟩
  change (if Cc.a.eval u4.flags then u3.regs.rdx else u3.regs.rcx) = _
  have neg (f : Flags) : Cc.a.eval f = (! Cc.be.eval f) := by simp [Cc.eval]
  rw [neg]
  rw [test,total,cap,peerLimit]
  by_cases h : q.maxStreams+(state.peerDone+1) ≤ 2^60
  · rw [decide_eq_true h,Nat.min_eq_right h];rfl
  · rw [decide_eq_false h,Nat.min_eq_left (by omega)];rfl

end Quic.StreamTell.X86_64
