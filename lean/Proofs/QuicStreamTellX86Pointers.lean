import Proofs.QuicStreamTellX86Slide
import Proofs.QuicStreamTellTrim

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

def pointersLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+501,4,[]⟩,
   ⟨b.entry+505,4,[]⟩,
   ⟨b.entry+509,3,[]⟩,
   ⟨b.entry+512,3,[]⟩]

theorem pointersScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (pointersLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 501)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 505)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 509)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pointers (e : Loaded l a) (act : Active a s 501)
    (bank : Installed os.profile a.b (trimmed a.b m x n) (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x) :
    ∃ t, Path engine os.profile a.b (pointersLog a.b x) s t ∧
      Active a t 515 ∧
      Installed os.profile a.b (trimmed a.b m x n) (bytes t.mem) slots ∧
      t.regs.rsi = (compact a.b x n).src ∧ t.regs.rdi = (compact a.b x n).dst ∧
      t.regs.rcx = BitVec.ofNat 64 (x.data.length-n) := by
  have g := e.geometry
  let u0 := s
  have p0 : s.rip = a.b.entry+501 := act.pc
  have ptr : s.regs.r13 = blockPtr a.b x := base
  have size : s.regs.rax = BitVec.ofNat 64 n := amount
  have length : s.regs.rcx = BitVec.ofNat 64 (x.data.length-n) := len
  have r0 := at_inst501 (s := u0) e act.frame act.live p0
  let u1 := inst501 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+505 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst505 (s := u1) e act.frame act.live p1
  let u2 := inst505 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+509 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst509 (s := u2) e act.frame act.live p2
  let u3 := inst509 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+512 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst512 (s := u3) e act.frame act.live p3
  let u4 := inst512 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+515 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    bank,?_,?_,length⟩
  · change s.regs.r13+24+s.regs.rax = _
    rw [ptr,size];rfl
  · change s.regs.r13+24 = _
    rw [ptr];rfl

end Quic.StreamTell.X86_64
