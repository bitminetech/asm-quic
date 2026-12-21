import Proofs.QuicStreamTellX86PeerCap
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

def peerCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+1073,7,[(.read,b.connection+2168,8)]⟩,
   ⟨b.entry+1080,2,[]⟩]

theorem peerCheckScope (e : Loaded l a) : Scoped os.profile a.b (peerCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1073)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2168,8)) (show reads os.profile a.b (a.b.connection+2168) 8 from .inl (g.connRead (d := 2168) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1080)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerCheck (e : Loaded l a) (act : Active a s 1073)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (src : read64At (localBytes a.b m) (a.b.layout.conn+2168) = BitVec.ofNat 64 state.peerMax)
    (max : state.peerMax ≤ 2^60) (value : s.regs.rcx = BitVec.ofNat 64 (peerLimit q state)) :
    ∃ t, Path engine os.profile a.b (peerCheckLog a.b) s t ∧
      Active a t (if state.peerMax < peerLimit q state then 1082 else releasePC) ∧
      Installed os.profile a.b m (bytes t.mem) (staged a) ∧ t.regs.rcx = BitVec.ofNat 64 (peerLimit q state) := by
  have g := e.geometry
  let u0 := s
  have hit := g.connRead (d := 2168) (n := 8) (by decide) (by decide)
  have old := (bank.connField g (d := 2168) (by decide)).trans src
  have p0 : u0.rip = a.b.entry+1073 := act.pc
  have conn : s.regs.rbx = a.b.connection := act.connection
  have arg : s.mem.readSize .q (s.regs.rbx+2168) = BitVec.ofNat 64 state.peerMax := by
    rw [conn,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.connection+2168).toNat+8 ≤ 2^64 from subvalid g.state hit)]
    exact old
  have r0 := at_inst1073 (s := u0) e act.frame act.live p0
  let u1 := inst1073 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,s.regs.rbx+2168,8)]⟩] u0 u1 at r0
  rw [p0,conn] at r0
  have p1 : u1.rip = a.b.entry+1080 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1080 (s := u1) e act.frame act.live p1
  have test : Cc.be.eval u1.flags = decide (¬state.peerMax < peerLimit q state) := by
    change Cc.be.eval (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rbx+2168)) s.flags) = _
    rw [peerAtMost,value,arg]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,comparePeer q max])
  rw [inst1080,test] at r1
  by_cases h : state.peerMax < peerLimit q state
  · rw [if_pos h]
    rw [if_neg (by simp [h])] at r1
    let u2 := {u1 with rip := u1.rip+2}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+1082 := by change u1.rip+2 = _;rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append (r1),⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.live,act.direction,act.ambient⟩,bank,value⟩
  · rw [if_neg h]
    rw [if_pos (by simp [h])] at r1
    have canon := (e.executable _ (g.site (d := 1097) (by rw [size os];decide))).2
    have eq : u1.rip+2+15 = a.b.entry+1097 := by rw [p1];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r1
    let u2 := {u1 with rip := a.b.entry+1097}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+1097 := rfl
    exact ⟨u2,r0.append (r1),⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.live,act.direction,act.ambient⟩,bank,value⟩

end Quic.StreamTell.X86_64
