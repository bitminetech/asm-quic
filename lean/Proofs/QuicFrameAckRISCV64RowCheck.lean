import Proofs.QuicFrameAckRISCV64WidthGuard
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

def rowCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 366,fetchWidth (address b.entry 366) 366,[]⟩,
   ⟨address b.entry 370,fetchWidth (address b.entry 370) 370,[]⟩,
   ⟨address b.entry 374,fetchWidth (address b.entry 374) 374,[]⟩]

theorem rowCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (rowCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 366)
    (by change 366 + _ ≤ 536;have := (fw 366).2;omega) (fw 366).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 370)
    (by change 370 + _ ≤ 536;have := (fw 370).2;omega) (fw 370).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 374)
    (by change 374 + _ ≤ 536;have := (fw 374).2;omega) (fw 374).1 noAccess) ?_
  exact .empty

theorem rowCheck (e : Loaded l a) {q : Input} {u0 : RAMMachine} {m : Bytes} {ys : Slots}
    {prior count index : Nat} {hi len : Address}
    (act : Active l a q u0 366)
    (bank : Working .linuxRV a.b m (bytes a u0) (loopSlots a count prior index) ys)
    (room : index < Expected.capacity)
    (top : HasWord u0 28 (hi)) (width : HasWord u0 6 (len))
    (pos : HasWord u0 24 (BitVec.ofNat 64 index)) :
    ∃ t, Path engine .linuxRV a.b (rowCheckLog a.b) u0 t ∧
      Active l a q t 378 ∧
      Working .linuxRV a.b m (bytes a t) (loopSlots a count prior index) ys ∧
      HasWord t 23 (hi-len) ∧ HasWord t 28 (hi) ∧
      HasWord t 24 (BitVec.ofNat 64 index) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) := by
  have g := e.geometry
  change index < 763 at room
  have small : (BitVec.ofNat 64 index).toNat < (763 : Address).toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact room
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 28) (rhs := 6) (dst := 23) (by decide +kernel)
    (inst366 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ top width rfl
  let u1 := regStep l.actualEntry 366 u0 23 (hi-len)
  change At (a := a) l u1 370 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 366,
    fetchWidth (address l.actualEntry 366) 366,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 (hi-len) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 29) (by decide +kernel)
    (inst370 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 763 rfl
  let u2 := regStep l.actualEntry 370 u1 29 (763)
  change At (a := a) l u2 374 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 370,
    fetchWidth (address l.actualEntry 370) 370,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 29 (763) := word_set (validReg _ (by decide)) _
  have atIndex : HasWord u2 24 (BitVec.ofNat 64 index) := (pos.regKeep (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 24) (rhs := 29) (target := 476) (by decide +kernel)
    (inst374 u2 (e.controls _ p2.frame).2.2) .ge 102 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    atIndex h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg (Nat.not_le.mpr small)] at br
  obtain ⟨mv,pc⟩ := br
  let t := skipStep l.actualEntry 374 u2
  have r2 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 374,
    fetchWidth (address l.actualEntry 374) 374,[]⟩] u2 t at r2
  rw [← e.located.entry] at r2
  have lo : HasWord u2 23 (hi-len) := h1.regKeep (by decide)
  have high : HasWord u2 28 hi := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact top
  refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,bank,lo.skip,high.skip,atIndex.skip,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact vh
  · exact vh
  · exact vh

end Quic.FrameAck.RISCV64
