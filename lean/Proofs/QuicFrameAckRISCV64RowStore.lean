import Proofs.QuicFrameAckRISCV64RowLocate
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def rowStoreLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[(.write,workAt b (rowOffset i),8)]⟩,
   ⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[(.write,workAt b (rowOffset i+8),8)]⟩]

theorem rowStoreScope (e : Loaded l a) {i : Nat} (room : i < Expected.capacity) : Scoped .linuxRV a.b (rowStoreLog a.b i) := by
  have g := e.geometry
  have fit := rowFit room
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 536;have := (fw 384).2;omega) (fw 384).1 (singleAccess
      (x := (.write,workAt a.b (rowOffset i),8)) (.inr (.inl (g.workHit (d := (rowOffset i)) (by omega) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 536;have := (fw 388).2;omega) (fw 388).1 (singleAccess
      (x := (.write,workAt a.b (rowOffset i+8),8)) (.inr (.inl (g.workHit (d := (rowOffset i+8)) (by omega) (by decide)))))) ?_
  exact .empty

theorem rowStore (e : Loaded l a) {q : Input} {u0 : RAMMachine} {m : Bytes} {xs ys : Slots}
    {rs : List Range} {v : Range}
    (act : Active l a q u0 384)
    (bank : Working .linuxRV a.b m (bytes a u0) xs (rows rs ++ ys))
    (room : rs.length < Expected.capacity)
    (temps : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (loc : HasWord u0 29 (workAt a.b (rowOffset rs.length)))
    (lo : HasWord u0 23 (BitVec.ofNat 64 v.smallest))
    (hi : HasWord u0 28 (BitVec.ofNat 64 v.largest)) :
    ∃ t, Path engine .linuxRV a.b (rowStoreLog a.b rs.length) u0 t ∧
      Active l a q t 392 ∧
      Working .linuxRV a.b m (bytes a t) xs (rows (v::rs) ++ ys) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  let d := rowOffset rs.length
  let ptr := workAt a.b d
  let lval := BitVec.ofNat 64 v.smallest
  let hval := BitVec.ofNat 64 v.largest
  have g := e.geometry
  have fit : d+16 ≤ 12336 := rowFit room
  have low : writes .linuxRV a.b ptr 8 :=
    .inr (.inl (g.workHit (d := d) (by omega) (by decide)))
  have high : writes .linuxRV a.b (ptr+8) 8 := by
    rw [show ptr+8 = workAt a.b (d+8) from nextWord _ _]
    exact .inr (.inl (g.workHit (d := d+8) (by omega) (by decide)))
  have p0 := act.atSite
  have al : d%8 = 0 := by unfold d rowOffset;omega
  have ok1 : canWrite a.b ptr 8 ∧ ptr.toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := d) (by omega) al,low⟩,g.writeValid low⟩
  have ok2 : canWrite a.b (ptr+8) 8 ∧ (ptr+8).toNat+8 ≤ 2^64 := by
    refine ⟨⟨by decide,?_,high⟩,g.writeValid high⟩
    rw [show ptr+8 = workAt a.b (d+8) from nextWord _ _]
    exact g.workAligned (by omega) (by omega)
  have loc0 : reg u0 .x29 = ptr := by
    have eq : u0.regs.get? .x29 = some ptr := loc
    simp [reg,eq]
  let u1 := storeStep l.actualEntry 384 u0 (a.physical ptr) 8 (lval.setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 29) (src := 23) (by decide +kernel)
    (inst384 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ptr lval ptr loc lo 0 rfl (by change ptr+0 = ptr;simp) ok1.1 ok1.1.2.1
  have m1 := slot_store (off := 384) (w := lval) (s := u0) e ok1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 384,
    fetchWidth (address l.actualEntry 384) 384,[(.write,reg u0 .x29,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc0] at r0
  change At (a := a) l u1 388 at p1
  have pair : HasWord u1 29 ptr := loc.storeKeep
  have loc1 : reg u1 .x29 = workAt a.b d := by
    have eq : u1.regs.get? .x29 = some (workAt a.b d) := pair
    simp [reg,eq]
  let u2 := storeStep l.actualEntry 388 u1 (a.physical (ptr+8)) 8 (hval.setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 29) (src := 28) (by decide +kernel)
    (inst388 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ptr hval (ptr+8) pair hi.storeKeep 8 rfl rfl ok2.1 ok2.1.2.1
  have m2 := slot_store (off := 388) (w := hval) (s := u1) e ok2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 388,
    fetchWidth (address l.actualEntry 388) 388,[(.write,reg u1 .x29+8,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc1,nextWord] at r1
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_,?_⟩,bank.appendRange g room temps ?_,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals try iterate 2 (apply HasWord.storeKeep)
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · change bytes a (storeStep _ _ u1 _ _ _) = _
    rw [m2]
    change Quic.StreamFree.Registered.written (bytes a (storeStep _ _ u0 _ _ _)) _ _ = _
    rw [m1]
  all_goals exact vh

end Quic.FrameAck.RISCV64
