import Proofs.QuicFrameAckRISCV64GapGuard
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

def widthGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[]⟩,
   ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[]⟩]

theorem widthGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (widthGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 536;have := (fw 358).2;omega) (fw 358).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by change 362 + _ ≤ 536;have := (fw 362).2;omega) (fw 362).1 noAccess) ?_
  exact .empty

theorem widthGuard (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    {prior need len : Address}
    (act : Active l a q u0 358)
    (in23 : HasWord u0 23 (prior))
    (in7 : HasWord u0 7 (need))
    (in6 : HasWord u0 6 (len)) :
    ∃ t, Path engine .linuxRV a.b (widthGuardLog a.b) u0 t ∧
      Active l a q t (if (prior-need).toNat < len.toNat then 476 else 366) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 28 (prior-need) ∧
      HasWord t 6 (len) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 23) (rhs := 7) (dst := 28) (by decide +kernel)
    (inst358 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ in23 in7 rfl
  let u1 := regStep l.actualEntry 358 u0 28 (prior-need)
  change At (a := a) l u1 362 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 358,
    fetchWidth (address l.actualEntry 358) 358,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 28 (prior-need) := word_set (validReg _ (by decide)) _
  have length : HasWord u1 6 len := in6.regKeep (by decide)
  have br := one_bltu e p1 (lhs := 28) (rhs := 6) (target := 476) (by decide +kernel)
    (inst362 u1 (e.controls _ p1.frame).2.2) 114 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h1 length rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq] at br
  by_cases take : (prior-need).toNat < len.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 362 u1 (address l.actualEntry 476)
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 362,
      fetchWidth (address l.actualEntry 362) 362,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,
      h1.jump,length.jump,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 1 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact vh
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 362 u1
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 362,
      fetchWidth (address l.actualEntry 362) 362,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,
      h1.skip,length.skip,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 1 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact vh
    · exact vh
    · exact vh
    · exact vh

end Quic.FrameAck.RISCV64
