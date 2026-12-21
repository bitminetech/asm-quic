import Proofs.QuicFrameAckRISCV64Position
import Proofs.QuicFrameAckRISCV64Arguments
import Proofs.QuicFrameAckClip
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

def firstSelectFullLog (b : Buffers) : List Event :=
  [⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩,
   ⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩]

theorem firstSelectFullScope (e : Loaded l a) : Scoped .linuxRV a.b (firstSelectFullLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 536;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by change 168 + _ ≤ 536;have := (fw 168).2;omega) (fw 168).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 536;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 174)
    (by change 174 + _ ≤ 536;have := (fw 174).2;omega) (fw 174).1 noAccess) ?_
  exact .empty

def firstSelectShortLog (b : Buffers) : List Event :=
  [⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩]

theorem firstSelectShortScope (e : Loaded l a) : Scoped .linuxRV a.b (firstSelectShortLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 536;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by change 168 + _ ≤ 536;have := (fw 168).2;omega) (fw 168).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 536;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  exact .empty

def firstSelectLog (b : Buffers) (wire : Wire) :=
  if wire.length ≤ 8 then firstSelectShortLog b else firstSelectFullLog b

theorem firstSelectScope (e : Loaded l a) (wire : Wire) : Scoped .linuxRV a.b (firstSelectLog a.b wire) := by
  unfold firstSelectLog
  split
  · exact firstSelectShortScope e
  · exact firstSelectFullScope e

theorem firstSelect (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} (seg : Segment a.b m cur last wire)
    (act : Active l a q u0 164)
    (cursor : HasWord u0 10 cur) (stop : HasWord u0 11 last) :
    ∃ t, Path engine .linuxRV a.b (firstSelectLog a.b wire) u0 t ∧
      Active l a q t 176 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 cur ∧ HasWord t 13 (clipped .first wire) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 11) (rhs := 10) (dst := 13) (by decide +kernel)
    (inst164 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop cursor rfl
  let u1 := regStep l.actualEntry 164 u0 13 (last-cur)
  change At (a := a) l u1 168 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 164,
    fetchWidth (address l.actualEntry 164) 164,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 13 (last-cur) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 14) (by decide +kernel)
    (inst168 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 168 u1 14 (8)
  change At (a := a) l u2 170 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 168,
    fetchWidth (address l.actualEntry 168) 168,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 14 (8) := word_set (validReg _ (by decide)) _
  have dist : HasWord u2 13 (last-cur) := h1.regKeep (by decide)
  have size := seg.size
  have eq : (last-cur).toNat = wire.length := by
    rw [seg.distance,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have br := one_branch e p2 (lhs := 14) (rhs := 13) (target := 176) (by decide +kernel)
    (inst170 u2 (e.controls _ p2.frame).2.2)
    .ge 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h2 dist rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at br
  have pick := seg.clip .first
  rw [eq] at pick
  unfold firstSelectLog
  by_cases take : wire.length ≤ 8
  · rw [if_pos take]
    have cond : wire.length ≤ (8 : Address).toNat := take
    rw [if_pos cond,if_pos cond] at br
    change clipped .first wire = if wire.length ≤ (8 : Address).toNat then last-cur else 8 at pick
    rw [if_pos cond] at pick
    obtain ⟨mv,pc⟩ := br
    let u3 := jumpStep l.actualEntry 170 u2 (address l.actualEntry 176)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 170,
      fetchWidth (address l.actualEntry 170) 170,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    rw [pick]
    refine ⟨u3,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,dist.jump,?_,?_,?_,?_,?_⟩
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
    · exact cursor
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg take]
    have cond : ¬ wire.length ≤ (8 : Address).toNat := take
    rw [if_neg cond,if_neg cond] at br
    change clipped .first wire = if wire.length ≤ (8 : Address).toNat then last-cur else 8 at pick
    rw [if_neg cond] at pick
    obtain ⟨mv,pc⟩ := br
    let u3 := skipStep l.actualEntry 170 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 170,
      fetchWidth (address l.actualEntry 170) 170,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have p3 : At (a := a) l u3 174 := pc
    have lim : HasWord u3 14 8 := h2.skip
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 14) (dst := 13) (by decide +kernel)
      (inst174 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl lim rfl
    rw [show (0 : Address) + (8) = 8 by simp] at mv3 p4
    let u4 := regStep l.actualEntry 174 u3 13 (8)
    change At (a := a) l u4 176 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 174,
      fetchWidth (address l.actualEntry 174) 174,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 13 (8) := word_set (validReg _ (by decide)) _
    rw [pick]
    refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨p4,?_,?_,?_,?_,?_,?_⟩,rfl,?_,h4,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply HasWord.regKeep _ (by decide)
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cursor
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh

def extraSelectFullLog (b : Buffers) : List Event :=
  [⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩,
   ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩,
   ⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩]

theorem extraSelectFullScope (e : Loaded l a) : Scoped .linuxRV a.b (extraSelectFullLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 536;have := (fw 276).2;omega) (fw 276).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 280)
    (by change 280 + _ ≤ 536;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 536;have := (fw 282).2;omega) (fw 282).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 536;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  exact .empty

def extraSelectShortLog (b : Buffers) : List Event :=
  [⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩,
   ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩]

theorem extraSelectShortScope (e : Loaded l a) : Scoped .linuxRV a.b (extraSelectShortLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 536;have := (fw 276).2;omega) (fw 276).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 280)
    (by change 280 + _ ≤ 536;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 536;have := (fw 282).2;omega) (fw 282).1 noAccess) ?_
  exact .empty

def extraSelectLog (b : Buffers) (wire : Wire) :=
  if wire.length ≤ 16 then extraSelectShortLog b else extraSelectFullLog b

theorem extraSelectScope (e : Loaded l a) (wire : Wire) : Scoped .linuxRV a.b (extraSelectLog a.b wire) := by
  unfold extraSelectLog
  split
  · exact extraSelectShortScope e
  · exact extraSelectFullScope e

theorem extraSelect (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} (seg : Segment a.b m cur last wire)
    (act : Active l a q u0 276)
    (cursor : HasWord u0 10 cur) (stop : HasWord u0 11 last) :
    ∃ t, Path engine .linuxRV a.b (extraSelectLog a.b wire) u0 t ∧
      Active l a q t 288 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 cur ∧ HasWord t 13 (clipped .extra wire) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 11) (rhs := 10) (dst := 13) (by decide +kernel)
    (inst276 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop cursor rfl
  let u1 := regStep l.actualEntry 276 u0 13 (last-cur)
  change At (a := a) l u1 280 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 276,
    fetchWidth (address l.actualEntry 276) 276,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 13 (last-cur) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 14) (by decide +kernel)
    (inst280 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 16 rfl
  let u2 := regStep l.actualEntry 280 u1 14 (16)
  change At (a := a) l u2 282 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 280,
    fetchWidth (address l.actualEntry 280) 280,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 14 (16) := word_set (validReg _ (by decide)) _
  have dist : HasWord u2 13 (last-cur) := h1.regKeep (by decide)
  have size := seg.size
  have eq : (last-cur).toNat = wire.length := by
    rw [seg.distance,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have br := one_branch e p2 (lhs := 14) (rhs := 13) (target := 288) (by decide +kernel)
    (inst282 u2 (e.controls _ p2.frame).2.2)
    .ge 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h2 dist rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at br
  have pick := seg.clip .extra
  rw [eq] at pick
  unfold extraSelectLog
  by_cases take : wire.length ≤ 16
  · rw [if_pos take]
    have cond : wire.length ≤ (16 : Address).toNat := take
    rw [if_pos cond,if_pos cond] at br
    change clipped .extra wire = if wire.length ≤ (16 : Address).toNat then last-cur else 16 at pick
    rw [if_pos cond] at pick
    obtain ⟨mv,pc⟩ := br
    let u3 := jumpStep l.actualEntry 282 u2 (address l.actualEntry 288)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 282,
      fetchWidth (address l.actualEntry 282) 282,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    rw [pick]
    refine ⟨u3,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,dist.jump,?_,?_,?_,?_,?_⟩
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
    · exact cursor
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg take]
    have cond : ¬ wire.length ≤ (16 : Address).toNat := take
    rw [if_neg cond,if_neg cond] at br
    change clipped .extra wire = if wire.length ≤ (16 : Address).toNat then last-cur else 16 at pick
    rw [if_neg cond] at pick
    obtain ⟨mv,pc⟩ := br
    let u3 := skipStep l.actualEntry 282 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 282,
      fetchWidth (address l.actualEntry 282) 282,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have p3 : At (a := a) l u3 286 := pc
    have lim : HasWord u3 14 16 := h2.skip
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 14) (dst := 13) (by decide +kernel)
      (inst286 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl lim rfl
    rw [show (0 : Address) + (16) = 16 by simp] at mv3 p4
    let u4 := regStep l.actualEntry 286 u3 13 (16)
    change At (a := a) l u4 288 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 286,
      fetchWidth (address l.actualEntry 286) 286,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 13 (16) := word_set (validReg _ (by decide)) _
    rw [pick]
    refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨p4,?_,?_,?_,?_,?_,?_⟩,rfl,?_,h4,?_,?_,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply HasWord.regKeep _ (by decide)
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cursor
    · exact vh
    · exact vh
    · exact vh
    · exact vh
    · exact vh

end Quic.FrameAck.RISCV64
