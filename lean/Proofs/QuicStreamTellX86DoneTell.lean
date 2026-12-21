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

def doneTellLog (b : Buffers) : List Event :=
  [⟨b.entry+1005,6,[]⟩,
   ⟨b.entry+1011,2,[]⟩]

theorem doneTellScope (e : Loaded l a) : Scoped os.profile a.b (doneTellLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1005)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1011)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem doneTell (e : Loaded l a) (act : Active a s 1005)
    (flag : s.regs.rax = w) :
    ∃ t, Path engine os.profile a.b (doneTellLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧
      Active a t (if (w &&& 24576) = 0 then 1125 else 1013) ∧ t.regs.rax = w := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+1005 := act.pc
  have r0 := at_inst1005 (s := u0) e act.frame act.live p0
  let u1 := inst1005 u0
  change Path engine os.profile a.b [⟨u0.rip,6,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1011 := by
    change u0.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1011 (s := u1) e act.frame act.live p1
  have test : Cc.e.eval u1.flags = decide ((w &&& 24576) = 0) := by
    have value : u0.regs.rax = w := flag
    change Cc.e.eval (Flags.logic .q (u0.regs.rax &&& 24576) u0.undefBit.1 u0.flags) = _
    rw [value]
    have trunc (z : Address) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,trunc]
    apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,decide_eq_true_eq]
  rw [inst1011,test] at r1
  by_cases h : (w &&& 24576) = 0
  · rw [if_pos h]
    rw [if_pos (by rw [decide_eq_true h] <;> decide)] at r1
    have canon := (e.executable _ (g.site (d := 1125) (by rw [size os];decide))).2
    have eq : u1.rip+2+112 = a.b.entry+1125 := by rw [p1];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r1
    let u2 := {u1 with rip := a.b.entry+1125}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+1125 := rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,flag⟩
  · rw [if_neg h]
    rw [if_neg (by rw [decide_eq_false h] <;> decide)] at r1
    let u2 := {u1 with rip := u1.rip+2}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have last : u2.rip = a.b.entry+1013 := by change u1.rip+2 = _;rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append (r1),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,flag⟩

end Quic.StreamTell.X86_64
