import Proofs.QuicFrameAckRISCV64LoopGate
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

def gapGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩,
   ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[]⟩]

theorem gapGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (gapGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 536;have := (fw 344).2;omega) (fw 344).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 536;have := (fw 346).2;omega) (fw 346).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 136,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 536;have := (fw 348).2;omega) (fw 348).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 144) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 536;have := (fw 350).2;omega) (fw 350).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 536;have := (fw 354).2;omega) (fw 354).1 noAccess) ?_
  exact .empty

theorem gapGuard (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    {prior cur gap len : Address}
    (act : Active l a q u0 344)
    (at136 : wordAt (bytes a u0) (cell .linuxRV a.b 136) = gap)
    (at144 : wordAt (bytes a u0) (cell .linuxRV a.b 144) = len)
    (in10 : HasWord u0 10 (cur))
    (in23 : HasWord u0 23 (prior)) :
    ∃ t, Path engine .linuxRV a.b (gapGuardLog a.b) u0 t ∧
      Active l a q t (if prior.toNat < (gap+2).toNat then 476 else 358) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 18 (cur) ∧
      HasWord t 23 (prior) ∧
      HasWord t 7 (gap+2) ∧
      HasWord t 6 (len) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 18) (by decide +kernel)
    (inst344 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl in10 rfl
  rw [show (0 : Address) + (cur) = cur by simp] at mv0 p1
  let u1 := regStep l.actualEntry 344 u0 18 (cur)
  change At (a := a) l u1 346 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 344,
    fetchWidth (address l.actualEntry 344) 344,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 18 (cur) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have rd1 : canRead a.b (cell .linuxRV a.b 136) 8 :=
    ⟨by decide,g.cellAlign (d := 136) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by decide) (by decide))))))⟩
  have val1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 136) 8 = gap :=
    (mappedWord (g.frameFit (d := 136) (by decide)) rfl).trans at136
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 5) (by decide +kernel)
    (inst346 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp1 136 rfl (cell .linuxRV a.b 136) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 346 u1 5 gap
  change At (a := a) l u2 348 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 346,
    fetchWidth (address l.actualEntry 346) 346,[(.read,reg u1 .x2+136,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have h2 : HasWord u2 5 gap := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have rd2 : canRead a.b (cell .linuxRV a.b 144) 8 :=
    ⟨by decide,g.cellAlign (d := 144) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 144) (by decide) (by decide))))))⟩
  have val2 : mappedBytes (mapping a u2) (cell .linuxRV a.b 144) 8 = len :=
    (mappedWord (g.frameFit (d := 144) (by decide)) rfl).trans at144
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 2) (dst := 6) (by decide +kernel)
    (inst348 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp2 144 rfl (cell .linuxRV a.b 144) rfl rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 348 u2 6 len
  change At (a := a) l u3 350 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 348,
    fetchWidth (address l.actualEntry 348) 348,[(.read,reg u2 .x2+144,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 sp2] at r2
  have h3 : HasWord u3 6 len := word_set (validReg _ (by decide)) _
  have gapVal : HasWord u3 5 gap := h2.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 5) (dst := 7) (by decide +kernel)
    (inst350 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ gapVal 2 rfl
  let u4 := regStep l.actualEntry 350 u3 7 (gap+2)
  change At (a := a) l u4 354 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 350,
    fetchWidth (address l.actualEntry 350) 350,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 7 (gap+2) := word_set (validReg _ (by decide)) _
  have fromPrior : HasWord u4 23 prior := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact in23
  have length : HasWord u4 6 len := h3.regKeep (by decide)
  have current : HasWord u4 18 cur := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h1
  have br := one_bltu e p4 (lhs := 23) (rhs := 7) (target := 476) (by decide +kernel)
    (inst354 u4 (e.controls _ p4.frame).2.2) 122 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) fromPrior h4 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq] at br
  by_cases take : prior.toNat < (gap+2).toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 354 u4 (address l.actualEntry 476)
    have r4 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 354,
      fetchWidth (address l.actualEntry 354) 354,[]⟩] u4 t at r4
    rw [← e.located.entry] at r4
    refine ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,
      current.jump,fromPrior.jump,h4.jump,length.jump,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 4 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact vh
    · exact vh
    · exact vh
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 354 u4
    have r4 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 354,
      fetchWidth (address l.actualEntry 354) 354,[]⟩] u4 t at r4
    rw [← e.located.entry] at r4
    refine ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,
      current.skip,fromPrior.skip,h4.skip,length.skip,?_,?_,?_⟩
    all_goals try intro v vh
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 4 (apply HasWord.regKeep _ (by decide))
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
