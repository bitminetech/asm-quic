import Proofs.QuicFrameAckRISCV64CopyBytes
import Proofs.QuicFrameAckRISCV64DelaySites
import Proofs.QuicFrameAckRISCV64FirstSites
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

def firstGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[]⟩,
   ⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[]⟩,
   ⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩]

theorem firstGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (firstGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 536;have := (fw 154).2;omega) (fw 154).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by change 156 + _ ≤ 536;have := (fw 156).2;omega) (fw 156).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 536;have := (fw 158).2;omega) (fw 158).1 noAccess) ?_
  exact .empty

theorem firstGuard (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    (act : Active l a q u0 154)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Path engine .linuxRV a.b (firstGuardLog a.b) u0 t ∧
      Active l a q t (if last.toNat ≤ cur.toNat then 230 else 162) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 10 (cur) ∧ HasWord t 11 (last) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 18) (dst := 10) (by decide +kernel)
    (inst154 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl cursor rfl
  rw [show (0 : Address) + (cur) = cur by simp] at mv0 p1
  let u1 := regStep l.actualEntry 154 u0 10 (cur)
  change At (a := a) l u1 156 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 154,
    fetchWidth (address l.actualEntry 154) 154,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (cur) := word_set (validReg _ (by decide)) _
  have endPos : HasWord u1 19 last := stop.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (inst156 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl endPos rfl
  rw [show (0 : Address) + (last) = last by simp] at mv1 p2
  let u2 := regStep l.actualEntry 156 u1 11 (last)
  change At (a := a) l u2 158 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 156,
    fetchWidth (address l.actualEntry 156) 156,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (last) := word_set (validReg _ (by decide)) _
  have a0 : HasWord u2 10 cur := h1.regKeep (by decide)
  have br := one_branch e p2 (lhs := 10) (rhs := 11) (target := 230) (by decide +kernel)
    (inst158 u2 (e.controls _ p2.frame).2.2)
    .ge 72 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    a0 h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 158 u2 (address l.actualEntry 230)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 158,
      fetchWidth (address l.actualEntry 158) 158,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,a0.jump,h2.jump,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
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
    · exact vh
    · exact vh
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 158 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 158,
      fetchWidth (address l.actualEntry 158) 158,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,a0.skip,h2.skip,?_,?_,?_,?_,?_⟩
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
    · exact vh
    · exact vh

def extraGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 268,fetchWidth (address b.entry 268) 268,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩]

theorem extraGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (extraGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 536;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by change 268 + _ ≤ 536;have := (fw 268).2;omega) (fw 268).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 536;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  exact .empty

theorem extraGuard (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    (act : Active l a q u0 266)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Path engine .linuxRV a.b (extraGuardLog a.b) u0 t ∧
      Active l a q t (if last.toNat ≤ cur.toNat then 340 else 274) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 10 (cur) ∧ HasWord t 11 (last) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 18) (dst := 10) (by decide +kernel)
    (inst266 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl cursor rfl
  rw [show (0 : Address) + (cur) = cur by simp] at mv0 p1
  let u1 := regStep l.actualEntry 266 u0 10 (cur)
  change At (a := a) l u1 268 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 266,
    fetchWidth (address l.actualEntry 266) 266,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (cur) := word_set (validReg _ (by decide)) _
  have endPos : HasWord u1 19 last := stop.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (inst268 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl endPos rfl
  rw [show (0 : Address) + (last) = last by simp] at mv1 p2
  let u2 := regStep l.actualEntry 268 u1 11 (last)
  change At (a := a) l u2 270 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 268,
    fetchWidth (address l.actualEntry 268) 268,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (last) := word_set (validReg _ (by decide)) _
  have a0 : HasWord u2 10 cur := h1.regKeep (by decide)
  have br := one_branch e p2 (lhs := 10) (rhs := 11) (target := 340) (by decide +kernel)
    (inst270 u2 (e.controls _ p2.frame).2.2)
    .ge 70 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    a0 h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 270 u2 (address l.actualEntry 340)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 270,
      fetchWidth (address l.actualEntry 270) 270,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,a0.jump,h2.jump,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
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
    · exact vh
    · exact vh
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 270 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 270,
      fetchWidth (address l.actualEntry 270) 270,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,a0.skip,h2.skip,?_,?_,?_,?_,?_⟩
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
    · exact vh
    · exact vh

end Quic.FrameAck.RISCV64
