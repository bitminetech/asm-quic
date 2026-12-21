import Proofs.QuicStreamTellARM64JumpZero
import Proofs.QuicStreamTellTrim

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

def shortenLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+476,4,[]⟩,
   ⟨b.entry+480,4,[(.write,blockPtr b x+16,8)]⟩]

theorem shortenScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (shortenLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,blockPtr a.b x+16,8)) (show writes os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def Remaining (t : Arm64.State) (x : Segment) (n : Nat) :=
  reg t 10 = BitVec.ofNat 64 (x.data.length-n)

theorem shorten (e : Loaded l a) (act : Active a s partialPC)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : LengthReg s x)
    (span : BlockSpan a.b x) (lt : n < x.data.length) :
    ∃ t, Path engine os.profile a.b (shortenLog a.b x) s t ∧
      Active a t 484 ∧
      Installed os.profile a.b (shortened a.b m x n) (bytes t.mem) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 16) (by decide)
  have p0 : s.pc = a.b.entry+476 := act.pc
  have ptr : reg s 22 = blockPtr a.b x := base
  have size : reg s 24 = BitVec.ofNat 64 n := amount
  have length : reg s 10 = BitVec.ofNat 64 (x.data.length) := len
  have r0 := at_inst476 (s := u0) e act.frame act.live p0
  let u1 := inst476 u0
  change Path engine os.profile a.b [⟨a.b.entry+476,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+480 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst480 (s := u1) e act.frame act.live p1 (act.frame.write e _ _ (by change writes os.profile a.b (reg s 22+16) 8;rw [ptr];exact .inl rd))
  let u2 := inst480 u1
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[(.write,reg s 22+16,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+484 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u2) (x := blockPtr a.b x+16)
    (w := BitVec.ofNat 64 (x.data.length-n)) (.inl rd) (by rw [← shrink (Nat.le_of_lt lt),← ptr,← length,← size];rfl)
  have after := bank.writeState g rd store
  refine ⟨u2,r0.append (r1),
    ⟨frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    after,base,amount,?_⟩
  change reg s 10-reg s 24 = _
  rw [length,size,shrink (Nat.le_of_lt lt)]

end Quic.StreamTell.ARM64
