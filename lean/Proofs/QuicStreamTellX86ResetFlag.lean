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

def resetFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+672,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+676,6,[]⟩]

theorem resetFlagScope (e : Loaded l a) : Scoped os.profile a.b (resetFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetFlag (e : Loaded l a) (act : Active a s 672)
    (src0 : wordAt (bytes s.mem) (a.b.stream+48) = w) :
    ∃ t, Path engine os.profile a.b (resetFlagLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 8) = 0 then 816 else 682) := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have p0 : u0.rip = a.b.entry+672 := act.pc
  have stream : s.regs.rbp = a.b.stream := act.stream
  have val0 : s.mem.readSize .q (s.regs.rbp+48) = w := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact src0
  have r0 := at_inst672 (s := u0) e act.frame act.live p0
  let u1 := inst672 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbp+48,1)]⟩] u0 u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+676 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst676 (s := u1) e act.frame act.live p1
  have test : Cc.e.eval u1.flags = decide ((w &&& 8) = 0) := by
    have bit := byteTest s.mem (s.regs.rbp+48) s.undefBit.1 s.flags 3 (by decide)
    rw [val0] at bit
    change Cc.e.eval _ = (w &&& 8 == 0) at bit
    exact bit.trans (by apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,decide_eq_true_eq])
  rw [inst676,test] at r1
  by_cases h : (w &&& 8) = 0
  · rw [if_pos h]
    rw [if_pos (by rw [decide_eq_true h] <;> decide)] at r1
    have canon := (e.executable _ (g.site (d := 816) (by rw [size os];decide))).2
    have eq : u1.rip+6+134 = a.b.entry+816 := by rw [p1];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r1
    let u2 := {u1 with rip := a.b.entry+816}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+816 := rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩⟩
  · rw [if_neg h]
    rw [if_neg (by rw [decide_eq_false h] <;> decide)] at r1
    let u2 := {u1 with rip := u1.rip+6}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+682 := by change u1.rip+6 = _;rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩⟩

end Quic.StreamTell.X86_64
