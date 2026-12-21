import Proofs.QuicFrameAckRISCV64Stage
import Proofs.QuicFrameAckRestore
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

def firstStatusLog (b : Buffers) : List Event :=
  [⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[]⟩]

theorem firstStatusScope (e : Loaded l a) : Scoped .linuxRV a.b (firstStatusLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 536;have := (fw 218).2;omega) (fw 218).1 noAccess) ?_
  exact .empty

theorem firstStatus (e : Loaded l a) {q : Input} {u0 : RAMMachine} {value : Address}
    (act : Active l a q u0 218) (code : u0.regs.get? .x10 = some value) :
    ∃ t, Path engine .linuxRV a.b (firstStatusLog a.b) u0 t ∧
      Active l a q t (if value = 0 then 220 else 230) ∧ bytes a t = bytes a u0 ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have br := one_branch e act.atSite (lhs := 10) (rhs := 0) (target := 230) (by decide +kernel)
    (inst218 u0 (e.controls _ act.atSite.frame).2.1) .ne 12 value 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases zero : value = 0
  · rw [if_neg (fun bad => bad zero),if_neg (fun bad => bad zero)] at br
    rw [if_pos zero]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 218 u0
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 218,
      fetchWidth (address l.actualEntry 218) 218,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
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
  · rw [if_pos zero,if_pos zero] at br
    rw [if_neg zero]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 218 u0 (address l.actualEntry 230)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 218,
      fetchWidth (address l.actualEntry 218) 218,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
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

def firstPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem firstPointerScope (e : Loaded l a) : Scoped .linuxRV a.b (firstPointerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 536;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  exact .empty

theorem firstPointer (e : Loaded l a) {q : Input} {u0 : RAMMachine} {value : Address}
    (act : Active l a q u0 234) (code : u0.regs.get? .x10 = some value) :
    ∃ t, Path engine .linuxRV a.b (firstPointerLog a.b) u0 t ∧
      Active l a q t (if value = 0 then 490 else 238) ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 value ∧ (∀ v, HasWord u0 11 v → HasWord t 11 v) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have br := one_branch e act.atSite (lhs := 10) (rhs := 0) (target := 490) (by decide +kernel)
    (inst234 u0 (e.controls _ act.atSite.frame).2.2) .eq 256 value 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases zero : value = 0
  · rw [if_pos zero,if_pos zero] at br
    rw [if_pos zero]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 234 u0 (address l.actualEntry 490)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 234,
      fetchWidth (address l.actualEntry 234) 234,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact code
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg zero,if_neg zero] at br
    rw [if_neg zero]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 234 u0
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 234,
      fetchWidth (address l.actualEntry 234) 234,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact code
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh

def extraStatusLog (b : Buffers) : List Event :=
  [⟨address b.entry 330,fetchWidth (address b.entry 330) 330,[]⟩]

theorem extraStatusScope (e : Loaded l a) : Scoped .linuxRV a.b (extraStatusLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 330)
    (by change 330 + _ ≤ 536;have := (fw 330).2;omega) (fw 330).1 noAccess) ?_
  exact .empty

theorem extraStatus (e : Loaded l a) {q : Input} {u0 : RAMMachine} {value : Address}
    (act : Active l a q u0 330) (code : u0.regs.get? .x10 = some value) :
    ∃ t, Path engine .linuxRV a.b (extraStatusLog a.b) u0 t ∧
      Active l a q t (if value = 0 then 332 else 340) ∧ bytes a t = bytes a u0 ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have br := one_branch e act.atSite (lhs := 10) (rhs := 0) (target := 340) (by decide +kernel)
    (inst330 u0 (e.controls _ act.atSite.frame).2.1) .ne 10 value 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases zero : value = 0
  · rw [if_neg (fun bad => bad zero),if_neg (fun bad => bad zero)] at br
    rw [if_pos zero]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 330 u0
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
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
  · rw [if_pos zero,if_pos zero] at br
    rw [if_neg zero]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 330 u0 (address l.actualEntry 340)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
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

def extraPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[]⟩]

theorem extraPointerScope (e : Loaded l a) : Scoped .linuxRV a.b (extraPointerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 536;have := (fw 342).2;omega) (fw 342).1 noAccess) ?_
  exact .empty

theorem extraPointer (e : Loaded l a) {q : Input} {u0 : RAMMachine} {value : Address}
    (act : Active l a q u0 342) (code : u0.regs.get? .x10 = some value) :
    ∃ t, Path engine .linuxRV a.b (extraPointerLog a.b) u0 t ∧
      Active l a q t (if value = 0 then 490 else 344) ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 value ∧ (∀ v, HasWord u0 11 v → HasWord t 11 v) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have br := one_branch e act.atSite (lhs := 10) (rhs := 0) (target := 490) (by decide +kernel)
    (inst342 u0 (e.controls _ act.atSite.frame).2.1) .eq 148 value 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases zero : value = 0
  · rw [if_pos zero,if_pos zero] at br
    rw [if_pos zero]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 342 u0 (address l.actualEntry 490)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 342,
      fetchWidth (address l.actualEntry 342) 342,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact code
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg zero,if_neg zero] at br
    rw [if_neg zero]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 342 u0
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 342,
      fetchWidth (address l.actualEntry 342) 342,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact code
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh

end Quic.FrameAck.RISCV64
