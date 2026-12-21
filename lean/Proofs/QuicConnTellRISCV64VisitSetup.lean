import Proofs.QuicConnTellRISCV64VisitWrite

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

def visitSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[]⟩,
   ⟨address b.entry 300,fetchWidth (address b.entry 300) 300,[]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩]

theorem visitSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (visitSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 536;have := (fw 298).2;omega) (fw 298).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by change 300 + _ ≤ 536;have := (fw 300).2;omega) (fw 300).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 536;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 536;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  exact .empty

variable {v : Address}

structure VisitArgs (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  active : Active l a s 306
  arena : HasWord s 10 a.b.arena
  request : HasWord s 11 (scratchAt .linuxRV a.b 16)
  actions : HasWord s 12 a.b.actions
  freed : HasWord s 13 (scratchAt .linuxRV a.b 40)

theorem setupVisit (e : Loaded l a) (act : Active l a s 298)
    (ptr : HasWord s 18 v) :
    ∃ t, Path engine .linuxRV a.b (visitSetupLog a.b) s t ∧
      VisitArgs l a t ∧ HasWord t 18 v ∧ bytes a t = bytes a s := by
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst298 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl act.arena rfl
  rw [show (0 : Address)+a.b.arena = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 298 u0 10 (a.b.arena)
  change At (a := a) l u1 300 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 298,
    fetchWidth (address l.actualEntry 298) 298,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 300) p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst300 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (act.sp.regKeep (by decide)) 128 rfl
  let u2 := regStep l.actualEntry 300 u1 11 (cell .linuxRV a.b 128)
  change At (a := a) l u2 302 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 300,
    fetchWidth (address l.actualEntry 300) 300,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  have actions : HasWord u2 26 a.b.actions := by
    apply HasWord.regKeep _ (by decide)
    exact act.actions.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 26) (dst := 12) (by decide +kernel)
    (inst302 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl actions rfl
  rw [show (0 : Address)+a.b.actions = a.b.actions by simp] at mv2 p3
  let u3 := regStep l.actualEntry 302 u2 12 (a.b.actions)
  change At (a := a) l u3 304 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 302,
    fetchWidth (address l.actualEntry 302) 302,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (a.b.actions) := word_set (validReg _ (by decide)) _
  have sp : HasWord u3 2 (a.b.fp .linuxRV) := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact act.sp
  obtain ⟨mv3,p4⟩ := one_addi e (off := 304) p3 (src := 2) (dst := 13) (by decide +kernel)
    (inst304 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp 152 rfl
  let u4 := regStep l.actualEntry 304 u3 13 (cell .linuxRV a.b 152)
  change At (a := a) l u4 306 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 304,
    fetchWidth (address l.actualEntry 304) 304,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 13 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (w : Address) (src : HasWord s j w)
      (ok : xreg j ≠ .x10 ∧ xreg j ≠ .x11 ∧ xreg j ≠ .x12 ∧ xreg j ≠ .x13) : HasWord u4 j w := by
    apply HasWord.regKeep _ ok.2.2.2
    apply HasWord.regKeep _ ok.2.2.1
    apply HasWord.regKeep _ ok.2.1
    exact src.regKeep ok.1
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨⟨p4,sp.regKeep (by decide),keep _ _ act.arena (by decide),keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),keep _ _ act.connection (by decide)⟩,
      ?_,?_,h3.regKeep (by decide),h4⟩,keep _ _ ptr (by decide),rfl⟩
  · iterate 3 apply HasWord.regKeep _ (by decide)
    exact h1
  · iterate 2 apply HasWord.regKeep _ (by decide)
    exact h2

end Quic.ConnTell.RISCV64
