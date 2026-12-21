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

def rootLog (b : Buffers) : List Event :=
  [⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[(.read,b.connection+2184,8)]⟩]

theorem rootScope (e : Loaded l a) : Scoped .linuxRV a.b (rootLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 536;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 536;have := (fw 252).2;omega) (fw 252).1 (singleAccess
      (x := (.read,a.b.connection+2184,8)) (.inl (g.connRead (d := 2184) (by decide) (by decide))))) ?_
  exact .empty


theorem rootStep (e : Loaded l a) {u0 : RAMMachine} {v : Address} (act : Active l a u0 248)
    (input : wordAt (bytes a u0) (a.b.connection+2184) = v) :
    ∃ t, Path engine .linuxRV a.b (rootLog a.b) u0 t ∧ Active l a t 256 ∧
      HasWord t 18 v ∧ bytes a t = bytes a u0 := by
  have g := e.geometry
  have hit := g.connRead (d := 2184) (n := 8) (by decide) (by decide)
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 248) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst248 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 248 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 252 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 248,
    fetchWidth (address l.actualEntry 248) 248,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have loc : reg u1 .x31+137 = a.b.connection+2184 := by
    have h : u1.regs.get? .x31 = some (a.b.connection+2047) := h1
    simp [reg,h,BitVec.add_assoc]
  have rd : canRead a.b (a.b.connection+2184) 8 :=
    ⟨by decide,g.connAligned (d := 2184) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u1) (a.b.connection+2184) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 18) (by decide +kernel)
    (inst252 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1 137 rfl
    (a.b.connection+2184) (by rw [BitVec.add_assoc];rfl) rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv1 p2
  let u2 := regStep l.actualEntry 252 u1 18 v
  change At (a := a) l u2 256 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 252,fetchWidth (address l.actualEntry 252) 252,
    [(.read,reg u1 .x31+137,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc] at r1
  have h2 : HasWord u2 18 v := word_set (validReg _ (by decide)) _
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_⟩,h2,rfl⟩
  all_goals iterate 2 apply HasWord.regKeep _ (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.actions
  · exact act.reserve
  · exact act.connection

def againLog (b : Buffers) : List Event :=
  [⟨address b.entry 310,fetchWidth (address b.entry 310) 310,[]⟩]

theorem againScope (e : Loaded l a) : Scoped .linuxRV a.b (againLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 310)
    (by change 310 + _ ≤ 536;have := (fw 310).2;omega) (fw 310).1 noAccess) ?_
  exact .empty


theorem againStep (e : Loaded l a) {v : Address} (act : Active l a s 310)
    (ptr : HasWord s 18 v) :
    ∃ t, Path engine .linuxRV a.b (againLog a.b) s t ∧ Active l a t 256 ∧
      HasWord t 18 v ∧ bytes a t = bytes a s := by
  obtain ⟨mv,p⟩ := one_jal e act.atSite (dest := 256) (by decide +kernel)
    (inst310 s (e.controls _ act.atSite.frame).2.1) (-54) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 310 s (address l.actualEntry 256)
  have step := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 310,
    fetchWidth (address l.actualEntry 310) 310,[]⟩] s t at step
  rw [← e.located.entry] at step
  refine ⟨_,step,⟨p,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals apply jump_keeps _ (by decide) (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.actions
  · exact act.reserve
  · exact act.connection
  · exact ptr

def indexLog (b : Buffers) : List Event :=
  [⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[]⟩,
   ⟨address b.entry 258,fetchWidth (address b.entry 258) 258,[]⟩]

theorem indexScope (e : Loaded l a) : Scoped .linuxRV a.b (indexLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 536;have := (fw 256).2;omega) (fw 256).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 258)
    (by change 258 + _ ≤ 536;have := (fw 258).2;omega) (fw 258).1 noAccess) ?_
  exact .empty


theorem indexStep (e : Loaded l a) {v : Address} (act : Active l a s 256)
    (ptr : HasWord s 18 v) :
    ∃ t, Path engine .linuxRV a.b (indexLog a.b) s t ∧ Active l a t (if v = -1 then 312 else 262) ∧
      HasWord t 18 v ∧ bytes a t = bytes a s := by
  let u1 := s
  have p1 := act.atSite
  obtain ⟨mv1,p2⟩ := one_addi e (off := 256) p1 (src := 0) (dst := 5) (by decide +kernel)
    (inst256 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u2 := regStep l.actualEntry 256 u1 5 (-1)
  change At (a := a) l u2 258 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 256,
    fetchWidth (address l.actualEntry 256) 256,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (-1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 18) (rhs := 5) (target := 312) (by decide +kernel)
    (inst258 u2 (e.controls _ p2.frame).2.2)
    .eq 54 _ (-1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (ptr.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v = -1
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,p⟩ := br
    let t := jumpStep l.actualEntry 258 u2 (address l.actualEntry 312)
    change At (a := a) l t 312 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 258,
      fetchWidth (address l.actualEntry 258) 258,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r1.append r2,⟨p,?_,?_,?_,?_,?_⟩,?_,rfl⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact ptr
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,p⟩ := br
    let t := skipStep l.actualEntry 258 u2
    change At (a := a) l t 262 at p
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 258,
      fetchWidth (address l.actualEntry 258) 258,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r1.append r2,⟨p,?_,?_,?_,?_,?_⟩,?_,rfl⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 1 (first | apply HasWord.regKeep _ (by decide) | skip)
    · exact act.sp
    · exact act.arena
    · exact act.actions
    · exact act.reserve
    · exact act.connection
    · exact ptr


end Quic.ConnTell.RISCV64
