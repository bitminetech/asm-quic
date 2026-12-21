import Proofs.QuicStreamTellX86Shorten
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

def slideLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+497,4,[(.read,blockPtr b x+8,8),(.write,blockPtr b x+8,8)]⟩]

theorem slideScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (slideLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 497)
    (by rw [size os];decide) (by decide) ?_) .empty
  intro op h
  rcases List.mem_cons.mp h with rfl|h
  · exact (.inl (span.field g (d := 8) (by decide)) : reads os.profile a.b (blockPtr a.b x+8) 8)
  · cases List.mem_singleton.mp h
    exact (.inl (span.field g (d := 8) (by decide)) : writes os.profile a.b (blockPtr a.b x+8) 8)

theorem slide (e : Loaded l a) (act : Active a s 497)
    (bank : Installed os.profile a.b (shortened a.b m x n) (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x)
    (offset : wordAt m (blockPtr a.b x+8) = BitVec.ofNat 64 x.offset) :
    ∃ t, Path engine os.profile a.b (slideLog a.b x) s t ∧
      Active a t 501 ∧
      Installed os.profile a.b (trimmed a.b m x n) (bytes t.mem) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 8) (by decide)
  have p0 : s.rip = a.b.entry+497 := act.pc
  have ptr : s.regs.r13 = blockPtr a.b x := base
  have size : s.regs.rax = BitVec.ofNat 64 n := amount
  have length : s.regs.rcx = BitVec.ofNat 64 (x.data.length-n) := len
  have old : s.mem.readSize .q (s.regs.r13+8) = BitVec.ofNat 64 x.offset := by
    rw [ptr,Quic.TPWrite.X86_64.read_word _ _ (show (blockPtr a.b x+8).toNat+8 ≤ 2^64 from subvalid g.state rd)]
    exact bank.afterShorten g span offset
  have r0 := at_inst497 (s := u0) e act.frame act.live p0
  let u1 := inst497 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.r13+8,8),(.write,s.regs.r13+8,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+501 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u1) (x := blockPtr a.b x+8)
    (w := BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n) (.inl rd) (by rw [← ptr,← old,← size];rfl)
  have after := bank.writeState g rd store
  refine ⟨u1,r0,
    ⟨frame,p1,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    after,base,amount,len⟩

end Quic.StreamTell.X86_64
