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

def pendingGoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[]⟩,
   ⟨address b.entry 320,fetchWidth (address b.entry 320) 320,[]⟩]

theorem pendingGoneScope (e : Loaded l a) : Scoped .linuxRV a.b (pendingGoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 536;have := (fw 312).2;omega) (fw 312).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 536;have := (fw 316).2;omega) (fw 316).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by change 320 + _ ≤ 536;have := (fw 320).2;omega) (fw 320).1 noAccess) ?_
  exact .empty


theorem pendingGoneStep (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 312)
    (input : wordAt (bytes a u0) (a.b.connection+72) = v) :
    ∃ t, Path engine .linuxRV a.b (pendingGoneLog a.b) u0 t ∧
      Active l a t (if v &&& 4 = 0 then 504 else 324) ∧
      bytes a t = bytes a u0 ∧ HasWord t 5 v := by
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
    (inst312 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 72 rfl
    (a.b.connection+72) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 312 u0 5 v
  change At (a := a) l u1 316 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 312,
    fetchWidth (address l.actualEntry 312) 312,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 316) p1 (src := 5) (dst := 6) (by decide +kernel)
    (inst316 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 4 rfl
  let u2 := regStep l.actualEntry 316 u1 6 (v &&& 4)
  change At (a := a) l u2 320 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 316,
    fetchWidth (address l.actualEntry 316) 316,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (v &&& 4) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 6) (rhs := 0) (target := 504) (by decide +kernel)
    (inst320 u2 (e.controls _ p2.frame).2.2)
    .eq 184 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v &&& 4 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 320 u2 (address l.actualEntry 504)
    change At (a := a) l t 504 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 320,
      fetchWidth (address l.actualEntry 320) 320,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact h1
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 320 u2
    change At (a := a) l t 324 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 320,
      fetchWidth (address l.actualEntry 320) 320,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact h1

def earlyLog (b : Buffers) : List Event :=
  [⟨address b.entry 324,fetchWidth (address b.entry 324) 324,[(.read,b.connection+8,8)]⟩,
   ⟨address b.entry 328,fetchWidth (address b.entry 328) 328,[]⟩,
   ⟨address b.entry 330,fetchWidth (address b.entry 330) 330,[]⟩]

theorem earlyScope (e : Loaded l a) : Scoped .linuxRV a.b (earlyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 324)
    (by change 324 + _ ≤ 536;have := (fw 324).2;omega) (fw 324).1 (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads .linuxRV a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by change 328 + _ ≤ 536;have := (fw 328).2;omega) (fw 328).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 330)
    (by change 330 + _ ≤ 536;have := (fw 330).2;omega) (fw 330).1 noAccess) ?_
  exact .empty


theorem earlyStep (e : Loaded l a) {u0 : RAMMachine} {v fl : Address}
    (act : Active l a u0 324)
    (input : wordAt (bytes a u0) (a.b.connection+8) = v)
    (prev : HasWord u0 5 fl) :
    ∃ t, Path engine .linuxRV a.b (earlyLog a.b) u0 t ∧
      Active l a t (if v.toNat < 3 then 504 else 334) ∧
      bytes a t = bytes a u0 ∧ HasWord t 5 fl := by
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
    (inst324 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 8 rfl
    (a.b.connection+8) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 324 u0 6 v
  change At (a := a) l u1 328 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 324,
    fetchWidth (address l.actualEntry 324) 324,[(.read,reg u0 .x9+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 6 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 328) p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst328 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
  let u2 := regStep l.actualEntry 328 u1 7 (3)
  change At (a := a) l u2 330 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 328,
    fetchWidth (address l.actualEntry 328) 328,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 7 (3) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 504) (by decide +kernel)
    (inst330 u2 (e.controls _ p2.frame).2.2)
    174 _ 3 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h1.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [show (3 : Address).toNat = 3 from rfl,decide_eq_true_eq] at br
  by_cases take : v.toNat < 3
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 330 u2 (address l.actualEntry 504)
    change At (a := a) l t 504 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact prev
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 330 u2
    change At (a := a) l t 334 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨p,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact prev

def visibleLog (b : Buffers) : List Event :=
  [⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[]⟩]

theorem visibleScope (e : Loaded l a) : Scoped .linuxRV a.b (visibleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 536;have := (fw 334).2;omega) (fw 334).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by change 338 + _ ≤ 536;have := (fw 338).2;omega) (fw 338).1 noAccess) ?_
  exact .empty


theorem visibleStep (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 334)
    (prev : HasWord u0 5 v) :
    ∃ t, Path engine .linuxRV a.b (visibleLog a.b) u0 t ∧
      Active l a t (if v &&& 1 ≠ 0 then 408 else 342) ∧
      bytes a t = bytes a u0 := by
  have g := e.geometry
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_andi e (off := 334) p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst334 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ prev 1 rfl
  let u1 := regStep l.actualEntry 334 u0 6 (v &&& 1)
  change At (a := a) l u1 338 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 334,
    fetchWidth (address l.actualEntry 334) 334,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (v &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 6) (rhs := 0) (target := 408) (by decide +kernel)
    (inst338 u1 (e.controls _ p1.frame).2.2)
    .ne 70 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v &&& 1 ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 338 u1 (address l.actualEntry 408)
    change At (a := a) l t 408 at p
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 338,
      fetchWidth (address l.actualEntry 338) 338,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 338 u1
    change At (a := a) l t 342 at p
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 338,
      fetchWidth (address l.actualEntry 338) 338,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection

def inboundLog (b : Buffers) : List Event :=
  [⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[]⟩]

theorem inboundScope (e : Loaded l a) : Scoped .linuxRV a.b (inboundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 536;have := (fw 342).2;omega) (fw 342).1 (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads .linuxRV a.b (a.b.connection+16) 8 from .inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 536;have := (fw 346).2;omega) (fw 346).1 noAccess) ?_
  exact .empty


theorem inboundStep (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 342)
    (input : wordAt (bytes a u0) (a.b.connection+16) = v) :
    ∃ t, Path engine .linuxRV a.b (inboundLog a.b) u0 t ∧
      Active l a t (if v ≠ 0 then 492 else 350) ∧
      bytes a t = bytes a u0 := by
  have g := e.geometry
  have p0 := act.atSite
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have place : reg u0 .x9 = a.b.connection := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+16) 8 :=
    ⟨by decide,g.connAligned (d := 16) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+16) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 6) (by decide +kernel)
    (inst342 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 16 rfl
    (a.b.connection+16) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 342 u0 6 v
  change At (a := a) l u1 346 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 342,
    fetchWidth (address l.actualEntry 342) 342,[(.read,reg u0 .x9+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 6 v := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 6) (rhs := 0) (target := 492) (by decide +kernel)
    (inst346 u1 (e.controls _ p1.frame).2.2)
    .ne 146 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 346 u1 (address l.actualEntry 492)
    change At (a := a) l t 492 at p
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
      fetchWidth (address l.actualEntry 346) 346,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 346 u1
    change At (a := a) l t 350 at p
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
      fetchWidth (address l.actualEntry 346) 346,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨p,?_,?_,?_,?_,?_⟩,rfl⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection

end Quic.ConnTell.RISCV64
