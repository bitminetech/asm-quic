import Proofs.QuicStreamTellARM64Shorten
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

def slideLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+484,4,[(.read,blockPtr b x+8,8)]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[(.write,blockPtr b x+8,8)]⟩]

theorem slideScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (slideLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+8,8)) (show reads os.profile a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,blockPtr a.b x+8,8)) (show writes os.profile a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  exact .empty

theorem slide (e : Loaded l a) (act : Active a s 484)
    (bank : Installed os.profile a.b (shortened a.b m x n) (bytes s.mem) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x)
    (offset : wordAt m (blockPtr a.b x+8) = BitVec.ofNat 64 x.offset) :
    ∃ t, Path engine os.profile a.b (slideLog a.b x) s t ∧
      Active a t 496 ∧
      Installed os.profile a.b (trimmed a.b m x n) (bytes t.mem) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 8) (by decide)
  have p0 : s.pc = a.b.entry+484 := act.pc
  have ptr : reg s 22 = blockPtr a.b x := base
  have size : reg s 24 = BitVec.ofNat 64 n := amount
  have length : reg s 10 = BitVec.ofNat 64 (x.data.length-n) := len
  have old : s.mem.read64 (reg s 22+8) = BitVec.ofNat 64 x.offset := by
    rw [ptr,Quic.TPWrite.ARM64.read_word _ _ (show (blockPtr a.b x+8).toNat+8 ≤ 2^64 from subvalid g.state rd)]
    exact bank.afterShorten g span offset
  have r0 := at_inst484 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by change reads os.profile a.b (reg s 22+8) 8;rw [ptr];exact .inl rd))
  let u1 := inst484 u0
  change Path engine os.profile a.b [⟨a.b.entry+484,4,[(.read,reg s 22+8,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+488 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst488 (s := u1) e act.frame act.live p1
  let u2 := inst488 u1
  change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+492 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst492 (s := u2) e act.frame act.live p2 (act.frame.write e _ _ (by change writes os.profile a.b (reg s 22+8) 8;rw [ptr];exact .inl rd))
  let u3 := inst492 u2
  change Path engine os.profile a.b [⟨a.b.entry+492,4,[(.write,reg s 22+8,8)]⟩] u2 u3 at r2
  rw [ptr] at r2
  have p3 : u3.pc = a.b.entry+496 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u3) (x := blockPtr a.b x+8)
    (w := BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n) (.inl rd) (by rw [← ptr,← old,← size];rfl)
  have after := bank.writeState g rd store
  refine ⟨u3,r0.append (r1.append (r2)),
    ⟨frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    after,base,amount,len⟩

end Quic.StreamTell.ARM64
