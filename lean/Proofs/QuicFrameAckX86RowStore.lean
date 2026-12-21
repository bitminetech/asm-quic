import Proofs.QuicFrameAckX86RowLocate
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowStoreLog (os : OS) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+588,3,[(.write,workAt b (rowOffset i),8)]⟩,
   ⟨b.entry+591,4,[(.write,workAt b (rowOffset i+8),8)]⟩]

theorem rowStoreScope (e : Loaded l a) {i : Nat} (room : i < Expected.capacity) : Scoped os.profile a.b (rowStoreLog os a.b i) := by
  have g := e.geometry
  have fit := rowFit room
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b (rowOffset i),8)) (.inr (.inl (g.workHit (d := (rowOffset i)) (by omega) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 591)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b (rowOffset i+8),8)) (.inr (.inl (g.workHit (d := (rowOffset i+8)) (by omega) (by decide)))))) ?_
  exact .empty

theorem rowStore (e : Loaded l a) {q : Input} {u0 : Cpu} {m : Bytes} {xs ys : Slots}
    {rs : List Range} {v : Range}
    (act : Active a q u0 588)
    (bank : Working os.profile a.b m (bytes u0.mem) xs (rows rs ++ ys))
    (room : rs.length < Expected.capacity)
    (temps : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (loc : u0.regs.rax = workAt a.b (rowOffset rs.length))
    (lo : u0.regs.r9 = BitVec.ofNat 64 v.smallest)
    (hi : u0.regs.r8 = BitVec.ofNat 64 v.largest) :
    ∃ t, Path engine os.profile a.b (rowStoreLog os a.b rs.length) u0 t ∧
      Active a q t 595 ∧
      Working os.profile a.b m (bytes t.mem) xs (rows (v::rs) ++ ys) ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  let d := rowOffset rs.length
  let ptr := workAt a.b d
  let lval := BitVec.ofNat 64 v.smallest
  let hval := BitVec.ofNat 64 v.largest
  have g := e.geometry
  have fit : d+16 ≤ 12336 := rowFit room
  have low : writes os.profile a.b ptr 8 :=
    .inr (.inl (g.workHit (d := d) (by omega) (by decide)))
  have high : writes os.profile a.b (ptr+8) 8 := by
    rw [show ptr+8 = workAt a.b (d+8) from nextWord _ _]
    exact .inr (.inl (g.workHit (d := d+8) (by omega) (by decide)))
  have p0 := act.pc
  let u1 := inst588 u0
  have r0 := at_inst588 (s := u0) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+588,3,[(.write,u0.regs.rax,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) (t := u1) (w := lval)
    e act.frame low (by unfold ptr d lval;rw [← loc,← lo];rfl)
  have p1 : u1.rip = a.b.entry+591 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst591 u1
  have r1 := at_inst591 (s := u1) e f1 act.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
  change Path engine os.profile a.b [⟨a.b.entry+591,4,[(.write,u0.regs.rax+8,8)]⟩] u1 u2 at r1
  rw [loc,nextWord] at r1
  obtain ⟨f2,m2⟩ := store_at (s := u1) (t := u2) (w := hval)
    e f1 high (by unfold ptr d hval;rw [← loc,← hi];rfl)
  have p2 : u2.rip = a.b.entry+595 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨f2,p2,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,bank.appendRange g room temps (by rw [m2,m1]),rfl,rfl⟩

end Quic.FrameAck.X86_64
