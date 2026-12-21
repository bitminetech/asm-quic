import Proofs.QuicStreamTellX86GuardSites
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

variable {w v : Address}

def ackCountLog (b : Buffers) : List Event :=
  [⟨b.entry+816,4,[(.read,b.stream+112,8)]⟩,
   ⟨b.entry+820,7,[(.read,b.stream+344,8)]⟩,
   ⟨b.entry+827,6,[]⟩]

theorem ackCountScope (e : Loaded l a) : Scoped os.profile a.b (ackCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 816)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads os.profile a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads os.profile a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 827)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackCount (e : Loaded l a) (act : Active a s 816)
    (src0 : wordAt (bytes s.mem) (a.b.stream+112) = w)
    (src1 : wordAt (bytes s.mem) (a.b.stream+344) = v) :
    ∃ t, Path engine os.profile a.b (ackCountLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if w = v then 966 else 833) := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have p0 : u0.rip = a.b.entry+816 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have val0 : s.mem.readSize .q (s.regs.rbp+112) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+112).toNat+8 ≤ 2^64 from subvalid g.state rd112)]
    exact src0
  have val1 : s.mem.readSize .q (s.regs.rbp+344) = v := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+344).toNat+8 ≤ 2^64 from subvalid g.state rd344)]
    exact src1
  have r0 := at_inst816 (s := u0) e act.frame act.live p0
  let u1 := inst816 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbp+112,8)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+820 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst820 (s := u1) e act.frame act.live p1
  let u2 := inst820 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbp+344,8)]⟩] u1 u2 at r1
  rw [p1,stream] at r1
  have p2 : u2.rip = a.b.entry+827 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst827 (s := u2) e act.frame act.live p2
  have test : Cc.e.eval u2.flags = decide (w = v) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+112)) (s.mem.readSize .q (s.regs.rbp+344)) u1.flags) = _
    rw [cursorEq,val0,val1]
  rw [inst827,test] at r2
  by_cases h : w = v
  · rw [if_pos h]
    rw [if_pos (by rw [decide_eq_true h] <;> decide)] at r2
    have canon := (e.executable _ (g.site (d := 966) (by rw [size os];decide))).2
    have eq : u2.rip+6+133 = a.b.entry+966 := by rw [p2];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r2
    let u3 := {u2 with rip := a.b.entry+966}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have last : u3.rip = a.b.entry+966 := rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩⟩
  · rw [if_neg h]
    rw [if_neg (by rw [decide_eq_false h] <;> decide)] at r2
    let u3 := {u2 with rip := u2.rip+6}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have last : u3.rip = a.b.entry+833 := by change u2.rip+6 = _;rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩⟩

end Quic.StreamTell.X86_64
