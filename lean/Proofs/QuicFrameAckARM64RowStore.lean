import Proofs.QuicFrameAckARM64RowLocate
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowStoreLog (os : OS) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+480,4,[(.write,workAt b (rowOffset i),16)]⟩]

theorem rowStoreScope (e : Loaded l a) {i : Nat} (room : i < Expected.capacity) : Scoped os.profile a.b (rowStoreLog os a.b i) := by
  have g := e.geometry
  have fit := rowFit room
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b (rowOffset i),16)) (.inr (.inl (g.workHit (d := (rowOffset i)) (by omega) (by decide)))))) ?_
  exact .empty

theorem rowStore (e : Loaded l a) {q : Input} {u0 : Arm64.State} {m : Bytes} {xs ys : Slots}
    {rs : List Range} {v : Range}
    (act : Active a q u0 480)
    (bank : Working os.profile a.b m (bytes u0.mem) xs (rows rs ++ ys))
    (room : rs.length < Expected.capacity)
    (temps : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (loc : reg u0 13 = workAt a.b (rowOffset rs.length))
    (lo : reg u0 25 = BitVec.ofNat 64 v.smallest)
    (hi : reg u0 12 = BitVec.ofNat 64 v.largest) :
    ∃ t, Path engine os.profile a.b (rowStoreLog os a.b rs.length) u0 t ∧
      Active a q t 484 ∧
      Working os.profile a.b m (bytes t.mem) xs (rows (v::rs) ++ ys) ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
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
  have next : reg u0 13 + 0 + 8 = ptr+8 := by rw [loc,show workAt a.b (rowOffset rs.length) + 0 = ptr by simp [ptr,d]]
  let u1 := inst480 u0
  have r0 := at_inst480 (s := u0) e act.frame act.live p0
    (Framed.write (s := u0) e act.frame _ _ (by rw [loc];exact low))
    (Framed.write (s := u0) e act.frame _ _ (by rw [next];exact high))
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[(.write,reg u0 13,16)]⟩] u0 u1 at r0
  rw [loc] at r0
  let mid := {u0 with mem := u0.mem.write64 (reg u0 13) (reg u0 25)}
  obtain ⟨fr,m1⟩ := store_at (s := u0) (t := mid) (w := lval)
    e act.frame low (by unfold ptr d lval;rw [← loc,← lo])
  obtain ⟨f,m2⟩ := store_at (s := mid) (t := u1) (w := hval)
    e fr high (by unfold hval;rw [← next,← hi];rfl)
  have p1 : u1.pc = a.b.entry+484 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨f,p1,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,bank.appendRange g room temps (by rw [m2,m1]),rfl,rfl,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64
