import Proofs.QuicConnTellRISCV64Compare

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def eligibleLog (b : Buffers) : List Event :=
  [⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem eligibleScope (e : Loaded l a) : Scoped .linuxRV a.b (eligibleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 226)
    (by change 226 + _ ≤ 536;have := (fw 226).2;omega) (fw 226).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 230)
    (by change 230 + _ ≤ 536;have := (fw 230).2;omega) (fw 230).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 536;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  exact .empty


theorem eligibleStep (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 226)
    (input : wordAt (bytes a u0) (a.b.connection+72) = v) :
    ∃ t, Path engine .linuxRV a.b (eligibleLog a.b) u0 t ∧
      Active l a t (if v &&& 1 = 0 then 312 else 238) ∧
      bytes a t = bytes a u0 := by
  have g := e.geometry
  have p0 := act.atSite
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have place : reg u0 .x9 = a.b.connection := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+72) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst226 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 72 rfl
    (a.b.connection+72) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 226 u0 5 v
  change At (a := a) l u1 230 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 226,
    fetchWidth (address l.actualEntry 226) 226,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 230) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst230 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 1 rfl
  let u2 := regStep l.actualEntry 230 u1 5 (v &&& 1)
  change At (a := a) l u2 234 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 230,
    fetchWidth (address l.actualEntry 230) 230,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (v &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 5) (rhs := 0) (target := 312) (by decide +kernel)
    (inst234 u2 (e.controls _ p2.frame).2.2)
    .eq 78 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v &&& 1 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 234 u2 (address l.actualEntry 312)
    change At (a := a) l t 312 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 234,
      fetchWidth (address l.actualEntry 234) 234,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 234 u2
    change At (a := a) l t 238 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 234,
      fetchWidth (address l.actualEntry 234) 234,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection

def activeLog (b : Buffers) : List Event :=
  [⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[(.read,b.connection+8,8)]⟩,
   ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩]

theorem activeScope (e : Loaded l a) : Scoped .linuxRV a.b (activeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 536;have := (fw 238).2;omega) (fw 238).1 (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads .linuxRV a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 242)
    (by change 242 + _ ≤ 536;have := (fw 242).2;omega) (fw 242).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 536;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  exact .empty


theorem activeStep (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 238)
    (input : wordAt (bytes a u0) (a.b.connection+8) = v) :
    ∃ t, Path engine .linuxRV a.b (activeLog a.b) u0 t ∧
      Active l a t (if v ≠ 2 then 312 else 248) ∧
      bytes a t = bytes a u0 := by
  have g := e.geometry
  have p0 := act.atSite
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have place : reg u0 .x9 = a.b.connection := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+8) 8 :=
    ⟨by decide,g.connAligned (d := 8) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+8) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 6) (by decide +kernel)
    (inst238 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 8 rfl
    (a.b.connection+8) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 238 u0 6 v
  change At (a := a) l u1 242 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 238,
    fetchWidth (address l.actualEntry 238) 238,[(.read,reg u0 .x9+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 6 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 242) p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst242 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u2 := regStep l.actualEntry 242 u1 7 (2)
  change At (a := a) l u2 244 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 242,
    fetchWidth (address l.actualEntry 242) 242,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 7 (2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 6) (rhs := 7) (target := 312) (by decide +kernel)
    (inst244 u2 (e.controls _ p2.frame).2.2)
    .ne 68 _ 2 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h1.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v ≠ 2
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 244 u2 (address l.actualEntry 312)
    change At (a := a) l t 312 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 244 u2
    change At (a := a) l t 248 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection

end Quic.ConnTell.RISCV64
