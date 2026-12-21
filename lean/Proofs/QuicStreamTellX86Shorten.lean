import Proofs.QuicStreamTellX86JumpZero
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

def shortenLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+490,3,[]⟩,
   ⟨b.entry+493,4,[(.write,blockPtr b x+16,8)]⟩]

theorem shortenScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (shortenLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 490)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 493)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,blockPtr a.b x+16,8)) (show writes os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def Remaining (t : Cpu) (x : Segment) (n : Nat) :=
  t.regs.rcx = BitVec.ofNat 64 (x.data.length-n)

theorem shorten (e : Loaded l a) (act : Active a s partialPC)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : LengthReg s x)
    (span : BlockSpan a.b x) (lt : n < x.data.length) :
    ∃ t, Path engine os.profile a.b (shortenLog a.b x) s t ∧
      Active a t 497 ∧
      Installed os.profile a.b (shortened a.b m x n) (bytes t.mem) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 16) (by decide)
  have p0 : s.rip = a.b.entry+490 := act.pc
  have ptr : s.regs.r13 = blockPtr a.b x := base
  have size : s.regs.rax = BitVec.ofNat 64 n := amount
  have length : s.regs.rcx = BitVec.ofNat 64 (x.data.length) := len
  have r0 := at_inst490 (s := u0) e act.frame act.live p0
  let u1 := inst490 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+493 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst493 (s := u1) e act.frame act.live p1
  let u2 := inst493 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.r13+16,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+497 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u2) (x := blockPtr a.b x+16)
    (w := BitVec.ofNat 64 (x.data.length-n)) (.inl rd) (by rw [← shrink (Nat.le_of_lt lt),← ptr,← length,← size];rfl)
  have after := bank.writeState g rd store
  refine ⟨u2,r0.append (r1),
    ⟨frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    after,base,amount,?_⟩
  change s.regs.rcx-s.regs.rax = _
  rw [length,size,shrink (Nat.le_of_lt lt)]

end Quic.StreamTell.X86_64
