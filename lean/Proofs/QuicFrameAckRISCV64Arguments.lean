import Proofs.QuicFrameAckRISCV64Guards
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

def firstArgumentsLog (b : Buffers) : List Event :=
  [⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[]⟩,
   ⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[]⟩,
   ⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[]⟩]

theorem firstArgumentsScope (e : Loaded l a) : Scoped .linuxRV a.b (firstArgumentsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 204)
    (by change 204 + _ ≤ 536;have := (fw 204).2;omega) (fw 204).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 206)
    (by change 206 + _ ≤ 536;have := (fw 206).2;omega) (fw 206).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by change 210 + _ ≤ 536;have := (fw 210).2;omega) (fw 210).1 noAccess) ?_
  exact .empty

theorem firstArguments (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    (act : Active l a q u0 204)
    (ptr : HasWord u0 14 (a.b.slot .linuxRV)) :
    ∃ t, Path engine .linuxRV a.b (firstArgumentsLog a.b) u0 t ∧
      Active l a q t 214 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 (a.b.slot .linuxRV) ∧
      HasWord t 11 (arg .linuxRV a.b 8) ∧
      HasWord t 12 (arg .linuxRV a.b 16) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 14) (dst := 10) (by decide +kernel)
    (inst204 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ptr rfl
  rw [show (0 : Address) + (a.b.slot .linuxRV) = a.b.slot .linuxRV by simp] at mv0 p1
  let u1 := regStep l.actualEntry 204 u0 10 (a.b.slot .linuxRV)
  change At (a := a) l u1 206 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 204,
    fetchWidth (address l.actualEntry 204) 204,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  have b1 : HasWord u1 14 (a.b.slot .linuxRV) := ptr.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 14) (dst := 11) (by decide +kernel)
    (inst206 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ b1 8 rfl
  let u2 := regStep l.actualEntry 206 u1 11 (arg .linuxRV a.b 8)
  change At (a := a) l u2 210 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 206,
    fetchWidth (address l.actualEntry 206) 206,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (arg .linuxRV a.b 8) := word_set (validReg _ (by decide)) _
  have b2 : HasWord u2 14 (a.b.slot .linuxRV) := b1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 14) (dst := 12) (by decide +kernel)
    (inst210 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ b2 16 rfl
  let u3 := regStep l.actualEntry 210 u2 12 (arg .linuxRV a.b 16)
  change At (a := a) l u3 214 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 210,
    fetchWidth (address l.actualEntry 210) 210,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (arg .linuxRV a.b 16) := word_set (validReg _ (by decide)) _
  have inp : HasWord u2 10 (a.b.slot .linuxRV) := h1.regKeep (by decide)
  refine ⟨u3,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_,?_⟩,rfl,inp.regKeep (by decide),
    h2.regKeep (by decide),h3,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    iterate 3 (apply HasWord.regKeep _ (by decide))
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

def extraArgumentsLog (b : Buffers) : List Event :=
  [⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[]⟩,
   ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
   ⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩]

theorem extraArgumentsScope (e : Loaded l a) : Scoped .linuxRV a.b (extraArgumentsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 536;have := (fw 316).2;omega) (fw 316).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 536;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 322)
    (by change 322 + _ ≤ 536;have := (fw 322).2;omega) (fw 322).1 noAccess) ?_
  exact .empty

theorem extraArguments (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    (act : Active l a q u0 316)
    (ptr : HasWord u0 14 (a.b.slot .linuxRV)) :
    ∃ t, Path engine .linuxRV a.b (extraArgumentsLog a.b) u0 t ∧
      Active l a q t 326 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 (a.b.slot .linuxRV) ∧
      HasWord t 11 (arg .linuxRV a.b 16) ∧
      HasWord t 12 (arg .linuxRV a.b 24) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 14) (dst := 10) (by decide +kernel)
    (inst316 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ptr rfl
  rw [show (0 : Address) + (a.b.slot .linuxRV) = a.b.slot .linuxRV by simp] at mv0 p1
  let u1 := regStep l.actualEntry 316 u0 10 (a.b.slot .linuxRV)
  change At (a := a) l u1 318 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 316,
    fetchWidth (address l.actualEntry 316) 316,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  have b1 : HasWord u1 14 (a.b.slot .linuxRV) := ptr.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 14) (dst := 11) (by decide +kernel)
    (inst318 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ b1 16 rfl
  let u2 := regStep l.actualEntry 318 u1 11 (arg .linuxRV a.b 16)
  change At (a := a) l u2 322 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 318,
    fetchWidth (address l.actualEntry 318) 318,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (arg .linuxRV a.b 16) := word_set (validReg _ (by decide)) _
  have b2 : HasWord u2 14 (a.b.slot .linuxRV) := b1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 14) (dst := 12) (by decide +kernel)
    (inst322 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ b2 24 rfl
  let u3 := regStep l.actualEntry 322 u2 12 (arg .linuxRV a.b 24)
  change At (a := a) l u3 326 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 322,
    fetchWidth (address l.actualEntry 322) 322,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (arg .linuxRV a.b 24) := word_set (validReg _ (by decide)) _
  have inp : HasWord u2 10 (a.b.slot .linuxRV) := h1.regKeep (by decide)
  refine ⟨u3,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_,?_⟩,rfl,inp.regKeep (by decide),
    h2.regKeep (by decide),h3,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    iterate 3 (apply HasWord.regKeep _ (by decide))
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
